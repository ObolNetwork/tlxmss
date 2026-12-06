module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Draws

/-!
# The pads of `rerand`

The pads of the hidden streams in the phase of `rerand`, as a function of the two cuts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P W σ : Type}

section Pads

variable [Field E] [Algebra Bit E] (K : Constants C E) (D : Coalition C)
  (stL stR : C.Party → Option (ExecState C P))

/-- The offset of term `T` is the sum of its owner's output copies in the two runs. -/
def offOf (T : C.Term) (g : ℕ) : Bit :=
  match stL (K.owner T), stR (K.owner T) with
  | some a, some b => a.pending.1 T g + b.pending.1 T g
  | _, _ => 0

/-- The sum of the offsets of the terms that the coalition lacks. -/
def offSum (g : ℕ) : Bit :=
  ∑ T ∈ Finset.univ.filter (fun T : C.Term => ¬ KnownTo D.1 T), offOf K stL stR T g

/-- The first hidden term takes the sum of the offsets if it has no filler. All other term pads
vanish. -/
def padTermOf (T : C.Term) (g : ℕ) : Bit :=
  if lackedTerm D.1 = some T ∧ T ∉ filledTerms K then offSum K D stL stR g else 0

/-- The target for operator `i` is the sum of the offsets if it fills the first hidden term, and
zero otherwise. -/
def padTarget (i : C.Party) (g : ℕ) : Bit :=
  if lackedTerm D.1 = some (K.filled i) then offSum K D stL stR g else 0

/-- The target of the sum of the pair pads of operator `i`. -/
def padE (i : C.Party) (g : ℕ) : Bit :=
  padTarget K D stL stR i g +
    ∑ T ∈ Finset.univ.filter (fun T : C.Term => K.owner T = i ∧ ¬ KnownTo D.1 T),
      offOf K stL stR T g +
    ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i ∧
      ¬ KnownTo D.1 T), padTermOf K D stL stR T g

/-- The owner of a term that the coalition lacks is honest. -/
theorem owner_honest {T : C.Term} (h : ¬ KnownTo D.1 T) : K.owner T ∉ D.1 :=
  fun m => h ⟨K.owner T, m, K.owner_held T⟩

/-- A sum over the honest owners of the terms is a sum over the terms that the coalition lacks. -/
private theorem sum_owner (p : C.Term → Prop) (f : C.Term → Bit) :
    ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
        ∑ T ∈ Finset.univ.filter (fun T : C.Term => p T ∧ K.owner T = i ∧ ¬ KnownTo D.1 T), f T =
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => p T ∧ ¬ KnownTo D.1 T), f T := by
  have inner : ∀ i : C.Party,
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => p T ∧ K.owner T = i ∧ ¬ KnownTo D.1 T), f T =
        ∑ T : C.Term, if p T ∧ K.owner T = i ∧ ¬ KnownTo D.1 T then f T else 0 := fun i =>
    Finset.sum_filter _ _
  simp only [inner]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : p T ∧ ¬ KnownTo D.1 T
  · rw [Finset.sum_eq_single (K.owner T)]
    · simp [h.1, h.2]
    · intro i _ hi
      simp [Ne.symm hi]
    · intro no
      exact absurd (by simpa using owner_honest K D h.2) no
  · have none : ∀ i : C.Party, ¬ (p T ∧ K.owner T = i ∧ ¬ KnownTo D.1 T) := fun i hh =>
      h ⟨hh.1, hh.2.2⟩
    simp [none, h]

/-- With no lacked term, no term has an offset. -/
theorem offSum_of_none (h : lackedTerm D.1 = none) (g : ℕ) : offSum K D stL stR g = 0 := by
  unfold offSum
  have empty : Finset.univ.filter (fun T : C.Term => ¬ KnownTo D.1 T) = ∅ := by
    refine Finset.filter_eq_empty_iff.2 fun T _ => ?_
    have := List.find?_eq_none.1 h T (ThresholdLeanXmss.Dkg.mem_terms T)
    simpa using this
  rw [empty, Finset.sum_empty]

/-- The pair-pad targets cancel when summed over the honest operators. -/
theorem padE_sum (g : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1), padE K D stL stR i g = 0 := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  unfold padE
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => K.owner T = i ∧ ¬ KnownTo D.1 T),
        offOf K stL stR T g = offSum K D stL stR g := by
    have h := sum_owner K D (fun _ => True) (fun T => offOf K stL stR T g)
    simp only [true_and] at h
    unfold offSum
    convert h
  have h3 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i ∧
        ¬ KnownTo D.1 T), padTermOf K D stL stR T g =
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ ¬ KnownTo D.1 T),
        padTermOf K D stL stR T g := by
    have h := sum_owner K D (fun T => T ∉ filledTerms K) (fun T => padTermOf K D stL stR T g)
    convert h
  rw [h2, h3]
  cases hl : lackedTerm D.1 with
  | none =>
    have z1 : ∀ i : C.Party, padTarget K D stL stR i g = 0 := fun i => by simp [padTarget, hl]
    have z3 : ∀ T : C.Term, padTermOf K D stL stR T g = 0 := fun T => by simp [padTermOf, hl]
    simp [z1, z3, offSum_of_none K D stL stR hl]
  | some fl =>
    have lacked : ¬ KnownTo D.1 fl := lackedTerm_not_known hl
    by_cases hf : fl ∈ filledTerms K
    · obtain ⟨i₀, _, hi₀⟩ := Finset.mem_map.1 hf
      have honest : i₀ ∉ D.1 := fun m => lacked ⟨i₀, m, hi₀ ▸ K.filled_held i₀⟩
      have t1 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
          padTarget K D stL stR i g = offSum K D stL stR g := by
        rw [Finset.sum_eq_single i₀]
        · simp [padTarget, hl, hi₀]
        · intro i _ hi
          have ne : fl ≠ K.filled i := fun e => hi (K.filled.injective (e ▸ hi₀.symm ▸ rfl))
          simp [padTarget, hl, ne]
        · intro no
          exact absurd (by simpa using honest) no
      have t3 : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧
          ¬ KnownTo D.1 T), padTermOf K D stL stR T g = 0 := by
        refine Finset.sum_eq_zero fun T hT => ?_
        have nf : T ∉ filledTerms K := (Finset.mem_filter.1 hT).2.1
        have ne : fl ≠ T := fun e => nf (e ▸ hf)
        simp [padTermOf, hl, ne]
      rw [t1, t3, add_zero, two]
    · have t1 : ∑ i ∈ Finset.univ.filter (fun i : C.Party => i ∉ D.1),
          padTarget K D stL stR i g = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have ne : fl ≠ K.filled i := fun e =>
          hf (e ▸ Finset.mem_map.2 ⟨i, Finset.mem_univ i, rfl⟩)
        simp [padTarget, hl, ne]
      have t3 : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧
          ¬ KnownTo D.1 T), padTermOf K D stL stR T g = offSum K D stL stR g := by
        rw [Finset.sum_eq_single fl]
        · simp [padTermOf, hl, hf]
        · intro T _ hT
          simp [padTermOf, hl, Ne.symm hT]
        · intro no
          exact absurd (by simp [hf, lacked]) no
      rw [t1, t3, zero_add, two]

/-- The symmetric pair pads for bit `g` sum to the target of each honest operator. -/
def padPairOf (g : ℕ) : C.Party → C.Party → Bit :=
  Classical.choose (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => padE K D stL stR i g)
    (padE_sum K D stL stR g))

/-- The pair pads are symmetric. -/
private theorem padPairOf_symm (g : ℕ) (i j : C.Party) :
    padPairOf K D stL stR g i j = padPairOf K D stL stR g j i :=
  (Classical.choose_spec (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => padE K D stL stR i g)
    (padE_sum K D stL stR g))).1 i j

/-- The pair pads of an honest operator with the other honest operators have the sum `padE`. -/
private theorem padPairOf_sum (g : ℕ) (i : C.Party) (hi : i ∉ D.1) :
    ∑ j ∈ (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i, padPairOf K D stL stR g i j =
      padE K D stL stR i g :=
  (Classical.choose_spec (exists_pad (fun x : Bit => CharTwo.add_self_eq_zero x)
    (Finset.univ.filter (fun i : C.Party => i ∉ D.1)) (fun i => padE K D stL stR i g)
    (padE_sum K D stL stR g))).2 i (by simpa using hi)

/-- The pads of the phase of `rerand`, for each name of a key. -/
def rerandPad : KeyName C → ℕ → Bit
  | .term T, g => padTermOf K D stL stR T g
  | .pair p, g => padPairOf K D stL stR g p.1.1 p.1.2
  | .parameter, _ => 0

/-- An honest operator uses the pair pad for an honest peer and zero for a corrupt peer. -/
private theorem padPair_rerandPad (i : C.Party) (hi : i ∉ D.1) (count g : ℕ) (hg : g < count)
    (j : C.Party) (hj : j ≠ i) :
    padPair D (rerandPad K D stL stR) i count j g =
      if j ∉ D.1 then padPairOf K D stL stR g i j else 0 := by
  unfold padPair
  rw [dite_eq_right hj]
  unfold Committee.pairOf
  by_cases hij : i < j
  · simp [hij, hg, Hidden, rerandPad, hi]
  · simp [hij, hg, Hidden, rerandPad, hi, padPairOf_symm K D stL stR g j i]

/-- An operator uses the term pad for a term the coalition lacks and zero for a known term. -/
private theorem padTerm_rerandPad (i : C.Party) (count g : ℕ) (hg : g < count) (T : C.Term)
    (hT : K.owner T = i) :
    padTerm D (rerandPad K D stL stR) i count T g =
      if ¬ KnownTo D.1 T then padTermOf K D stL stR T g else 0 := by
  have held : i ∈ C.holders T := hT ▸ K.owner_held T
  simp [padTerm, held, hg, Hidden, rerandPad]

/-- The difference between the two values of `u_i` is the target of operator `i`. -/
theorem rerandU_add (i : C.Party) (hi : i ∉ D.1) (a b : ExecState C P) (ha : stL i = some a)
    (hb : stR i = some b) (sa : a.ctx.self = i) (sb : b.ctx.self = i)
    (known : ∀ T, KnownTo D.1 T → a.pending.1 T = b.pending.1 T) (count : ℕ)
    (rzL rzR : PrssOutput C Bit) (rel : DrawRel D (rerandPad K D stL stR) count i rzL rzR)
    (g : ℕ) (hg : g < count) :
    rerandU K a rzL g = rerandU K b rzR g + padTarget K D stL stR i g := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hA : ∑ T ∈ Finset.univ.filter (fun T : C.Term => K.owner T = i), a.pending.1 T g =
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => K.owner T = i), b.pending.1 T g +
        ∑ T ∈ Finset.univ.filter (fun T : C.Term => K.owner T = i ∧ ¬ KnownTo D.1 T),
          offOf K stL stR T g := by
    rw [← Finset.filter_filter, Finset.sum_filter (s := Finset.univ.filter _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have own : K.owner T = i := (Finset.mem_filter.1 hT).2
    by_cases hk : KnownTo D.1 T
    · simp [hk, known T hk]
    · have off : offOf K stL stR T g = a.pending.1 T g + b.pending.1 T g := by
        simp [offOf, own, ha, hb]
      simp only [hk, not_false_eq_true, ite_true, off]
      linear_combination -(two (b.pending.1 T g))
  have hB : ∑ j ∈ Finset.univ.erase i, rzL.2 j g =
      ∑ j ∈ Finset.univ.erase i, rzR.2 j g + padE K D stL stR i g := by
    rw [← padPairOf_sum K D stL stR g i hi]
    have pads : ∑ j ∈ Finset.univ.erase i, padPair D (rerandPad K D stL stR) i count j g =
        ∑ j ∈ (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i,
          padPairOf K D stL stR g i j := by
      have e : (Finset.univ.filter (fun j : C.Party => j ∉ D.1)).erase i =
          (Finset.univ.erase i).filter (fun j : C.Party => j ∉ D.1) := by
        ext j
        simp [and_comm]
      rw [e, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      exact padPair_rerandPad K D stL stR i hi count g hg j (Finset.ne_of_mem_erase hj)
    rw [← pads, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => rel.2 j g
  have hC : ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i),
        rzL.1 T g =
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i),
        rzR.1 T g +
      ∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i ∧
        ¬ KnownTo D.1 T), padTermOf K D stL stR T g := by
    have e : Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i ∧
          ¬ KnownTo D.1 T) =
        (Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i)).filter
          (fun T : C.Term => ¬ KnownTo D.1 T) := by
      ext T
      simp [and_assoc]
    rw [e, Finset.sum_filter (s := Finset.univ.filter
        (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i))
        (p := fun T : C.Term => ¬ KnownTo D.1 T),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT => ?_
    have own : K.owner T = i := (Finset.mem_filter.1 hT).2.2
    rw [rel.1 T g, padTerm_rerandPad K D stL stR i count g hg T own]
  unfold rerandU ownerSum
  rw [sa, sb, hA, hB, hC]
  unfold padE
  linear_combination
    two (∑ T ∈ Finset.univ.filter (fun T : C.Term => K.owner T = i ∧ ¬ KnownTo D.1 T),
        offOf K stL stR T g) +
      two (∑ T ∈ Finset.univ.filter (fun T : C.Term => T ∉ filledTerms K ∧ K.owner T = i ∧
        ¬ KnownTo D.1 T), padTermOf K D stL stR T g)

end Pads

/-! ## The values to the coalition, and the phase of `rerand` -/

section Phase

open ThresholdLeanXmss.Mpc (Transports)

variable [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [finiteField : Fintype E]
  [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E)

/-- The hidden pair streams mask each value sent to the coalition, so the rerandomization
messages agree in the two runs. -/
theorem rerand_messages
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type} {P : Type} [DecidableEq ι]
    [∀ t, SampleableType (hs.Range t)] [Field E] [Fintype E] [Algebra Bit E]
    (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (hab : DrawsMid R (rerandPad K R.D cL.1.2 cR.1.2) (R.label pre) s.pendingWidth cL cR a b) :
    roundMessages R.D
        (fun x => rerandDraws (E := E) (hiddenHash real R.D) x.ctx x.run.label x.pending.2)
        (rerandOut (hiddenHash real R.D) K)
        (fun x rz inbox => pure (some (rerandState (hiddenHash real R.D) K x rz inbox)))
        cL.1.2 a.1 =
      roundMessages R.D
        (fun x => rerandDraws (E := E) (hiddenHash real R.D) x.ctx x.run.label x.pending.2)
        (rerandOut (hiddenHash real R.D) K)
        (fun x rz inbox => pure (some (rerandState (hiddenHash real R.D) K x rz inbox)))
        cR.1.2 b.1 := by
  funext c' i
  unfold roundMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · simp only [h, ]
    obtain ⟨hnoneL, hnoneR, hrel⟩ := hab.1 i
    cases hL : a.1 i with
    | none =>
      rw [hnoneR.2 hL]
      rfl
    | some rzL =>
      cases hR : b.1 i with
      | none => rw [hnoneR.1 hR] at hL; cases hL
      | some rzR =>
        have alive : ¬ (i ∈ R.D.1 ∨ cL.1.2 i = none) := fun no => by
          rw [hnoneL.2 no] at hL
          cases hL
        have hlive := rel.live i
        cases ha : cL.1.2 i with
        | none => exact absurd (Or.inr ha) alive
        | some xa =>
          rw [ha] at hlive
          cases hb : cR.1.2 i with
          | none => rw [hb] at hlive; cases hlive
          | some xb =>
            have sa := rel.scheduleL i xa ha
            have sb := rel.scheduleR i xb hb
            have selfL : xa.ctx.self = i := by rw [sa.1]; rfl
            have selfR : xb.ctx.self = i := by rw [sb.1]; rfl
            show (cutRound _ _ _ cL.1.2).2.1 i rzL c' = (cutRound _ _ _ cR.1.2).2.1 i rzR c'
            rw [cutRound_out _ _ _ ha, cutRound_out _ _ _ hb]
            unfold rerandOut
            rw [selfL, selfR, sa.2.2.2.2.2.1, sb.2.2.2.2.2.1]
            by_cases send : c' ≠ i ∧ c' ∈ C.holders (K.filled i)
            · simp only [send, ]
              have known : KnownTo R.D.1 (K.filled i) := ⟨c', h.1, send.2⟩
              have zero : ∀ g, padTarget K R.D cL.1.2 cR.1.2 i g = 0 := fun g => by
                have ne : lackedTerm R.D.1 ≠ some (K.filled i) := fun e =>
                  lackedTerm_not_known e known
                simp [padTarget, ne]
              have same : vector s.pendingWidth (rerandU K xa rzL) =
                  vector s.pendingWidth (rerandU K xb rzR) := by
                unfold vector
                refine List.map_congr_left fun g hg => ?_
                rw [rerandU_add K R.D cL.1.2 cR.1.2 i h.2 xa xb ha hb selfL selfR
                  (fun T hT => (rel.known i xa xb ha hb T hT).2.2.1) s.pendingWidth rzL rzR
                  (hrel rzL rzR hL hR) g (List.mem_range.1 hg), zero g, add_zero]
              rw [same]
            · simp only [send, ite_false]
  · simp only [h, ite_false]

end Phase

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Record

/-!
# Operator states after `rerand`

The output sharing before and after the round determines the values of the rerandomization
tuple.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E P : Type}

/-! ## The size of a coalition -/

/-- Each term has an honest holder because its holders outnumber the coalition. -/
theorem exists_honest_holder (D : Coalition C) (T : C.Term) :
    ∃ i, i ∉ D.1 ∧ i ∈ C.holders T := by
  by_contra h
  push Not at h
  have sub : C.holders T ⊆ D.1 := fun i hi => by
    by_contra hn
    exact h i hn hi
  have c1 := Finset.card_le_card sub
  have c2 : (C.holders T).card = 2 * C.t - 1 - (C.t - 1) := by
    simp [Committee.holders, Finset.card_compl, T.2, Committee.n]
  have := D.2
  have := C.one_le_t
  omega

/-- At least one operator is outside the coalition. -/
theorem exists_honest (D : Coalition C) : ∃ i : C.Party, i ∉ D.1 := by
  obtain ⟨T⟩ : Nonempty C.Term := by
    obtain ⟨T, _, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset C.Party))
      (n := C.t - 1) (by simp [Committee.n]; omega)
    exact ⟨⟨T, hT⟩⟩
  obtain ⟨i, hi, _⟩ := exists_honest_holder D T
  exact ⟨i, hi⟩

/-- The supplier of a term holds it. -/
theorem supplier_holds {D : Coalition C} {T : C.Term} {i : C.Party}
    (h : supplier D T = some i) : i ∈ C.holders T := by
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact this.2

/-- Each term has a supplier. -/
theorem supplier_some (D : Coalition C) (T : C.Term) : ∃ i, supplier D T = some i := by
  obtain ⟨i, hi, hT⟩ := exists_honest_holder D T
  refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, ?_, ?_⟩)
  · simp [Committee.parties]
  · simp [hi, hT]

/-- With all honest operators, each term has a copy. -/
theorem supplied_of_live {D : Coalition C} {st : C.Party → Option (ExecState C P)}
    (live : AllLive D st) : Supplied D st := by
  intro T
  obtain ⟨i, hs⟩ := supplier_some D T
  simpa [hs] using live i (supplier_honest hs)

/-- Two sharings with all honest operators whose copies at each honest holder differ by `c`. -/
theorem total_add (D : Coalition C) (st st' : C.Party → Option (ExecState C P))
    (f f' : ExecState C P → C.Term → Bit) (c : C.Term → Bit) (live : AllLive D st)
    (live' : AllLive D st')
    (h : ∀ i, i ∉ D.1 → ∀ T, i ∈ C.holders T → ∀ a b, st i = some a → st' i = some b →
      f a T = f' b T + c T) :
    total D st f = total D st' f' + ∑ T, c T := by
  unfold total
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => ?_
  obtain ⟨i, hs⟩ := supplier_some D T
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (live i (supplier_honest hs))
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (live' i (supplier_honest hs))
  simpa [hs, ha, hb] using h i (supplier_honest hs) T (supplier_holds hs) a b ha hb

/-- Entry `g` of a vector of `count` values. -/
theorem vector_getD {R : Type} [Zero R] {count g : ℕ} (hg : g < count) (u : ℕ → R) :
    (vector count u).getD g 0 = u g := by
  simp [vector, List.getD_eq_getElem?_getD, hg]

section State

variable (hash : Hash C (OracleComp (unifSpec + hs))) [fieldE : Field E] [bitAlgebra : Algebra Bit E]
  (K : Constants C E)

/-! ## One state -/

/-- The tuples before `rerand` stay. -/
private theorem rerandState_tuples_lt (x : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E)
    {k : ℕ} (hk : k < x.tuples.length) :
    (rerandState hash K x rz inbox).tuples[k]? = x.tuples[k]? :=
  List.getElem?_append_left hk

/-- The tuple of `rerand`. -/
private theorem rerandState_tuples_last (x : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E) :
    (rerandState hash K x rz inbox).tuples[x.tuples.length]? =
      some ⟨x.pending.1, one K, rerandZ hash K x rz inbox, x.pending.2, .peer⟩ := by
  simp [rerandState]

/-- The tuple of `rerand` at the length of the tuples before. -/
theorem rerandState_tuples_at (x : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E)
    {n : ℕ} (h : x.tuples.length = n) :
    (rerandState hash K x rz inbox).tuples[n]? =
      some ⟨x.pending.1, one K, rerandZ hash K x rz inbox, x.pending.2, .peer⟩ := by
  subst h
  exact rerandState_tuples_last hash K x rz inbox

/-- No tuple after the tuple of `rerand`. -/
private theorem rerandState_tuples_gt (x : ExecState C P) (rz : PrssOutput C Bit) (inbox : Mail C E)
    {k : ℕ} (hk : x.tuples.length < k) : (rerandState hash K x rz inbox).tuples[k]? = none := by
  apply List.getElem?_eq_none
  simp [rerandState]
  omega

/-- The schedule after `rerand`. -/
theorem Scheduled.rerand {s : Sym} {label : ℕ} {ctx : Context C} {x : ExecState C P}
    (h : Scheduled s label ctx x) (hst : s.stage = .selected) (rz : PrssOutput C Bit)
    (inbox : Mail C E) :
    Scheduled { s with stage := .rerandomized } (label + 1) ctx
      (rerandState hash K x rz inbox) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8, h9, _⟩ := h
  have width : s.pendingWidth = (circuitOutputs s.circuits).length := by
    simp [Sym.pendingWidth, hst]
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, h9, ?_⟩
  · change (x.tuples ++ [(⟨x.pending.1, one K, rerandZ hash K x rz inbox, x.pending.2, .peer⟩ :
      Tuple C)]).map Tuple.count = _
    rw [List.map_append, h5]
    simp [Sym.tupleCounts, hst, Sym.circuits, h6, width]
  · change x.pending.2 = _
    rw [h6]
    simp [Sym.pendingWidth, hst, Sym.circuits]
  · intro zero
    have c0 : x.pending.2 = 0 := by
      rw [h6, width]
      simpa [Sym.pendingWidth, Sym.circuits] using zero
    funext T g
    change rerandZ hash K x rz inbox T g = 0
    unfold rerandZ
    simp [c0]
  · change x.run.label + 1 = label + 1
    rw [h8]
  · intro T g hg
    change rerandZ hash K x rz inbox T g = 0
    unfold rerandZ
    have : x.ctx.self ∉ C.holders T ∨ x.pending.2 ≤ g := Or.inr hg
    simp [this]

/-- The copies of a term after `rerand`, from the copies before and the same new copy. -/
theorem sameAt_rerand {T : C.Term} {x y : ExecState C P} (h : SameAt T x y)
    (held : x.ctx.self ∈ C.holders T ↔ y.ctx.self ∈ C.holders T)
    (width : x.pending.2 = y.pending.2) (rzL rzR : PrssOutput C Bit) (inL inR : Mail C E)
    (hz : rerandZ hash K x rzL inL T = rerandZ hash K y rzR inR T) :
    SameAt T (rerandState hash K x rzL inL) (rerandState hash K y rzR inR) := by
  refine ⟨h.1, List.rel_append h.2.1
    (List.Forall₂.cons ⟨h.2.2.1, rfl, hz⟩ List.Forall₂.nil), hz, ?_⟩
  show (if x.ctx.self ∈ C.holders T then _ else _) = (if y.ctx.self ∈ C.holders T then _ else _)
  by_cases hx : x.ctx.self ∈ C.holders T
  · rw [ite_eq_left hx, ite_eq_left (held.1 hx), h.2.2.2, hz, width]
  · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (held.2 hy)), h.2.2.2]

/-- The new part of a history has one bit for each filled position. -/
theorem length_flatMap_toBits
    {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
    (hash : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E] (f : ℕ → Bit) (l : List ℕ) :
    (l.flatMap ((bitCodec (E := E) hash).toBits ∘ f)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [bitCodec]
    omega

/-- The copies before `rerand` are the same when the copies after it are the same. -/
private theorem SameAt.of_rerand {T : C.Term} {x y : ExecState C P} {rzx rzy : PrssOutput C Bit}
    {inx iny : Mail C E}
    (h : SameAt T (rerandState hash K x rzx inx) (rerandState hash K y rzy iny))
    (hx : x.ctx.self ∈ C.holders T) (hy : y.ctx.self ∈ C.holders T)
    (len : x.tuples.length = y.tuples.length) (width : x.pending.2 = y.pending.2) :
    SameAt T x y := by
  obtain ⟨h1, h2, _, h4⟩ := h
  change List.Forall₂ _
    (x.tuples ++ [(⟨x.pending.1, one K, rerandZ hash K x rzx inx, x.pending.2, .peer⟩ : Tuple C)])
    (y.tuples ++ [(⟨y.pending.1, one K, rerandZ hash K y rzy iny, y.pending.2, .peer⟩ :
      Tuple C)]) at h2
  have take := List.forall₂_take x.tuples.length h2
  have drop := List.forall₂_drop x.tuples.length h2
  rw [List.take_left' rfl, List.take_left' len.symm] at take
  rw [List.drop_left' rfl, List.drop_left' len.symm] at drop
  refine ⟨h1, take, (List.forall₂_cons.1 drop).1.1, ?_⟩
  change (if x.ctx.self ∈ C.holders T then _ else _) =
    (if y.ctx.self ∈ C.holders T then _ else _) at h4
  rw [ite_eq_left hx, ite_eq_left hy] at h4
  refine (List.append_inj' h4 ?_).1
  rw [length_flatMap_toBits, length_flatMap_toBits, width]

/-! ## The copies of one run -/

/-- Honest holders of a hidden term get the same copy from the filler or from the cached stream.
-/
theorem rerandZ_same (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (inbox : C.Party → Mail C E)
    (seeds : C.Term → Seed) (ρ count : ℕ) (cache : (StreamInput C →ₒ Bit).QueryCache)
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ x.pending.2 = count)
    (live : ∀ k, k ∉ D.1 → ∃ x rz, st k = some x ∧ rs k = some rz)
    (inH : ∀ j k x rz, k ∉ D.1 → st k = some x → rs k = some rz →
      inbox j k = rerandOut hash K x rz j)
    (record : ∀ k rz, rs k = some rz → ∀ T, k ∈ C.holders T → Hidden D (.term T) →
      ∀ g < count, cache (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (i j : C.Party) (xi xj : ExecState C P) (rzi rzj : PrssOutput C Bit)
    (hxi : st i = some xi) (hxj : st j = some xj) (hri : rs i = some rzi)
    (hrj : rs j = some rzj) (T : C.Term) (hT : ¬ KnownTo D.1 T) (hiT : i ∈ C.holders T)
    (hjT : j ∈ C.holders T) :
    rerandZ hash K xi rzi (inbox i) T = rerandZ hash K xj rzj (inbox j) T := by
  funext g
  unfold rerandZ
  rw [(self i xi hxi).1, (self i xi hxi).2, (self j xj hxj).1, (self j xj hxj).2]
  by_cases hg : count ≤ g
  · simp [hg]
  have hiT' : ¬ (i ∉ C.holders T ∨ count ≤ g) := by simp [hiT, hg]
  have hjT' : ¬ (j ∉ C.holders T ∨ count ≤ g) := by simp [hjT, hg]
  rw [ite_eq_right hiT', ite_eq_right hjT']
  by_cases hf : T ∈ filledTerms K
  · obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.1 hf
    have single : Finset.univ.filter (fun k : C.Party => K.filled k = T) = {k₀} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hk
        exact K.filled.injective (hk.trans hk₀.symm)
      · rintro rfl
        exact hk₀
    have honest : k₀ ∉ D.1 := fun m => hT ⟨k₀, m, hk₀ ▸ K.filled_held k₀⟩
    obtain ⟨xk, rk, hxk, hrk⟩ := live k₀ honest
    have val : ∀ (l : C.Party) (xl : ExecState C P) (rzl : PrssOutput C Bit), st l = some xl →
        rs l = some rzl → l ∈ C.holders T →
        (if k₀ = l then rerandU K xl rzl g else (bitCodec (E := E) hash).unpack (inbox l k₀) g) =
          rerandU K xk rk g := by
      intro l xl rzl hxl hrl hl
      by_cases e : k₀ = l
      · subst e
        obtain rfl := Option.some.inj (hxk.symm.trans hxl)
        obtain rfl := Option.some.inj (hrk.symm.trans hrl)
        exact ite_eq_left rfl
      · rw [ite_eq_right e, inH l k₀ xk rk honest hxk hrk]
        unfold rerandOut
        have send : l ≠ xk.ctx.self ∧ l ∈ C.holders (K.filled xk.ctx.self) := by
          rw [(self k₀ xk hxk).1]
          exact ⟨Ne.symm e, hk₀ ▸ hl⟩
        rw [ite_eq_left send, (self k₀ xk hxk).2]
        exact vector_getD (by omega) _
    rw [ite_eq_left hf, ite_eq_left hf, single, Finset.sum_singleton, Finset.sum_singleton,
      val i xi rzi hxi hri hiT, val j xj rzj hxj hrj hjT]
  · rw [ite_eq_right hf, ite_eq_right hf]
    have e1 := record i rzi hri T hiT hT g (by omega)
    have e2 := record j rzj hrj T hjT hT g (by omega)
    rw [e1] at e2
    exact Option.some.inj e2

/-! ## The copies of the two runs -/

/-- The new output sharing of an honest operator `j` in the two runs, when each honest operator
has a state and draws with the pads of `rerand`. The two copies of a term differ by the sum of the
offsets at the first term that the coalition lacks, and they are equal at each other term. -/
theorem rerandZ_add (D : Coalition C) (stL stR : C.Party → Option (ExecState C P))
    (rsL rsR : C.Party → Option (PrssOutput C Bit)) (count : ℕ)
    (selfL : ∀ k x, stL k = some x → x.ctx.self = k ∧ x.pending.2 = count)
    (selfR : ∀ k y, stR k = some y → y.ctx.self = k ∧ y.pending.2 = count)
    (known : ∀ k x y, stL k = some x → stR k = some y → ∀ T, KnownTo D.1 T →
      x.pending.1 T = y.pending.1 T)
    (live : ∀ k, k ∉ D.1 → ∃ x y rzL rzR,
      stL k = some x ∧ stR k = some y ∧ rsL k = some rzL ∧ rsR k = some rzR)
    (draws : ∀ k rzL rzR, rsL k = some rzL → rsR k = some rzR →
      DrawRel D (rerandPad K D stL stR) count k rzL rzR)
    (j : C.Party) (hj : j ∉ D.1) (inboxL inboxR : Mail C E)
    (inD : ∀ k ∈ D.1, inboxL k = inboxR k)
    (inH : ∀ k x y rzL rzR, k ∉ D.1 → stL k = some x → stR k = some y → rsL k = some rzL →
      rsR k = some rzR →
      inboxL k = rerandOut hash K x rzL j ∧ inboxR k = rerandOut hash K y rzR j)
    (x y : ExecState C P) (rzL rzR : PrssOutput C Bit) (hx : stL j = some x)
    (hy : stR j = some y) (hrL : rsL j = some rzL) (hrR : rsR j = some rzR) (T : C.Term)
    (g : ℕ) :
    rerandZ hash K x rzL inboxL T g = rerandZ hash K y rzR inboxR T g +
      (if j ∈ C.holders T ∧ g < count ∧ lackedTerm D.1 = some T then offSum K D stL stR g
        else 0) := by
  have uAdd : ∀ k xk yk rk rk', k ∉ D.1 → stL k = some xk → stR k = some yk → rsL k = some rk →
      rsR k = some rk' → ∀ g, g < count →
      rerandU K xk rk g = rerandU K yk rk' g + padTarget K D stL stR k g := by
    intro k xk yk rk rk' hk hxk hyk hrk hrk' g hg
    exact rerandU_add K D stL stR k hk xk yk hxk hyk (selfL k xk hxk).1 (selfR k yk hyk).1
      (known k xk yk hxk hyk) count rk rk' (draws k rk rk' hrk hrk') g hg
  unfold rerandZ
  rw [(selfL j x hx).1, (selfL j x hx).2, (selfR j y hy).1, (selfR j y hy).2]
  by_cases hc : j ∉ C.holders T ∨ count ≤ g
  · have no : ¬ (j ∈ C.holders T ∧ g < count ∧ lackedTerm D.1 = some T) := by
      rintro ⟨h1, h2, _⟩
      rcases hc with hc | hc
      · exact hc h1
      · omega
    simp only [hc, ite_true, no, ite_false, add_zero]
  · have held : j ∈ C.holders T := by
      by_contra no
      exact hc (Or.inl no)
    have hg : g < count := by
      by_contra no
      exact hc (Or.inr (by omega))
    have hcount : ¬ count ≤ g := by omega
    simp only [held, not_true_eq_false, false_or, hcount, ite_false, hg, true_and]
    by_cases hf : T ∈ filledTerms K
    · obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.1 hf
      have single : Finset.univ.filter (fun k : C.Party => K.filled k = T) = {k₀} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hk
          exact K.filled.injective (hk.trans hk₀.symm)
        · rintro rfl
          exact hk₀
      simp only [hf, ite_true, single, Finset.sum_singleton]
      have target : ∀ g, padTarget K D stL stR k₀ g =
          if lackedTerm D.1 = some T then offSum K D stL stR g else 0 := by
        intro g
        simp [padTarget, hk₀]
      by_cases hk : k₀ = j
      · subst hk
        simp only [ite_true]
        rw [uAdd k₀ x y rzL rzR hj hx hy hrL hrR g hg, target]
      · simp only [hk, ite_false]
        by_cases hkD : k₀ ∈ D.1
        · have knownT : KnownTo D.1 T := ⟨k₀, hkD, hk₀ ▸ K.filled_held k₀⟩
          have ne : lackedTerm D.1 ≠ some T := fun e => lackedTerm_not_known e knownT
          simp only [ne, ite_false, add_zero, inD k₀ hkD]
        · obtain ⟨xk, yk, rk, rk', hxk, hyk, hrk, hrk'⟩ := live k₀ hkD
          obtain ⟨eL, eR⟩ := inH k₀ xk yk rk rk' hkD hxk hyk hrk hrk'
          have send : j ≠ k₀ ∧ j ∈ C.holders (K.filled k₀) := ⟨Ne.symm hk, hk₀ ▸ held⟩
          have bitL : (bitCodec (E := E) hash).unpack (inboxL k₀) g = rerandU K xk rk g := by
            rw [eL]
            unfold rerandOut
            rw [(selfL k₀ xk hxk).1, (selfL k₀ xk hxk).2, ite_eq_left send]
            exact vector_getD hg _
          have bitR : (bitCodec (E := E) hash).unpack (inboxR k₀) g = rerandU K yk rk' g := by
            rw [eR]
            unfold rerandOut
            rw [(selfR k₀ yk hyk).1, (selfR k₀ yk hyk).2, ite_eq_left send]
            exact vector_getD hg _
          rw [bitL, bitR, uAdd k₀ xk yk rk rk' hkD hxk hyk hrk hrk' g hg, target]
    · simp only [hf, ite_false]
      rw [(draws j rzL rzR hrL hrR).1 T g]
      congr 1
      by_cases hk : KnownTo D.1 T
      · have ne : lackedTerm D.1 ≠ some T := fun e => lackedTerm_not_known e hk
        simp [padTerm, Hidden, hk, ne]
      · simp [padTerm, held, hg, Hidden, hk, rerandPad, padTermOf, hf]

/-! ## The new states of one run -/

section OneRun

variable (D : Coalition C) (st st' : C.Party → Option (ExecState C P)) (count n₀ : ℕ)

/-- Each new state is the state after `rerand` of an honest operator with a state before. -/
def RerandNew : Prop :=
  ∀ j a', st' j = some a' → j ∉ D.1 ∧
    ∃ x rz inbox, st j = some x ∧ a' = rerandState hash K x rz inbox

/-- The facts of the states before `rerand` that the sums use. -/
def RerandOld : Prop :=
  ∀ j x, st j = some x → x.ctx.self = j ∧ x.pending.2 = count ∧ x.tuples.length = n₀ ∧
    ∀ T g, count ≤ g → x.pending.1 T g = 0

variable {hash K D st st' count n₀}

/-- An honest operator that survives rerandomization already had a state before the round. -/
theorem RerandNew.allLive (new : RerandNew hash K D st st') (live : AllLive D st') :
    AllLive D st := by
  intro i hi
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (live i hi)
  obtain ⟨_, x, _, _, hx, _⟩ := new i a' ha'
  simp [hx]

/-- A sharing that `rerand` does not change keeps its value. -/
private theorem RerandNew.keep (new : RerandNew hash K D st st') (live : AllLive D st')
    (f : ExecState C P → C.Term → Bit)
    (hf : ∀ j x rz inbox, st j = some x → ∀ T, f (rerandState hash K x rz inbox) T = f x T) :
    total D st' f = total D st f := by
  have h := total_add D st' st f f (fun _ => 0) live (new.allLive live)
    (fun i _ T _ a' x ha' hx => by
      obtain ⟨_, x', rz, inbox, hx', rfl⟩ := new i a' ha'
      obtain rfl := Option.some.inj (hx.symm.trans hx')
      simp [hf i x rz inbox hx T])
  simpa using h

/-- If all honest operators survive and their copies agree after the round, their earlier copies
agree. -/
theorem RerandNew.noSplit (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (corrupt : ∀ i ∈ D.1, st i = none) (live : AllLive D st') (h : NoSplit st') :
    NoSplit st := by
  intro i j x y hx hy T hiT hjT
  have hi : i ∉ D.1 := fun m => by rw [corrupt i m] at hx; cases hx
  have hj : j ∉ D.1 := fun m => by rw [corrupt j m] at hy; cases hy
  obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (live i hi)
  obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (live j hj)
  obtain ⟨_, x', rzx, inx, hx', rfl⟩ := new i a' ha'
  obtain ⟨_, y', rzy, iny, hy', rfl⟩ := new j b' hb'
  obtain rfl := Option.some.inj (hx.symm.trans hx')
  obtain rfl := Option.some.inj (hy.symm.trans hy')
  obtain ⟨sx, wx, lx, _⟩ := old i x hx
  obtain ⟨sy, wy, ly, _⟩ := old j y hy
  exact (h i j _ _ ha' hb' T hiT hjT).of_rerand hash K (by rw [sx]; exact hiT)
    (by rw [sy]; exact hjT) (by rw [lx, ly]) (by rw [wx, wy])

/-- The tuples before `rerand` keep their additive errors. -/
theorem RerandNew.deviation_lt (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (live : AllLive D st') {k : ℕ} (hk : k < n₀) (g : ℕ) :
    deviation D st' k g = deviation D st k g := by
  have keep : ∀ (F : Tuple C → C.Term → Bit), total D st'
      (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) =
      total D st (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) := fun F =>
    new.keep live _ fun j x rz inbox hx T => by
      rw [rerandState_tuples_lt hash K x rz inbox (by rw [(old j x hx).2.2.1]; exact hk)]
  unfold deviation
  rw [keep (fun τ T => τ.z T g), keep (fun τ T => τ.x T g), keep (fun τ T => τ.y T g)]

/-- A tuple that no state has has no additive error. -/
private theorem RerandOld.deviation_ge (old : RerandOld st count n₀) {k : ℕ} (hk : n₀ ≤ k) (g : ℕ) :
    deviation D st k g = 0 := by
  have zero : ∀ (F : Tuple C → C.Term → Bit),
      total D st (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) = 0 := fun F =>
    total_eq_zero D st fun j x hx T => by
      rw [List.getElem?_eq_none (by rw [(old j x hx).2.2.1]; exact hk)]
      rfl
  unfold deviation
  rw [zero, zero, zero]
  ring

/-- With all honest operators after `rerand`, the cut before is clean when the cut after is. -/
private theorem RerandNew.clean (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (corrupt : ∀ i ∈ D.1, st i = none) (h : Clean D st') : Clean D st := by
  have live := new.allLive h.1
  refine ⟨live, supplied_of_live live, new.noSplit old corrupt h.1 h.2.2.1, fun k g => ?_⟩
  by_cases hk : k < n₀
  · rw [← new.deviation_lt old h.1 hk g]
    exact h.2.2.2 k g
  · exact old.deviation_ge (by omega) g

/-- The second operand of the rerandomization tuple reconstructs one when all honest operators
survive, because its shares encode the multiplicative identity. -/
theorem RerandNew.total_one (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (live : AllLive D st') (g : ℕ) :
    total D st' (fun a T => ((a.tuples[n₀]?).map (·.y T g)).getD 0) = 1 := by
  have h := total_add D st' st' (fun a T => ((a.tuples[n₀]?).map (·.y T g)).getD 0)
    (fun _ _ => 0) (fun T => one K T g) live live (fun i _ T _ a' _ ha' _ => by
      obtain ⟨_, x, rz, inbox, hx, rfl⟩ := new i a' ha'
      rw [← (old i x hx).2.2.1, rerandState_tuples_last]
      simp)
  rw [h, total_eq_zero D st' fun _ _ _ _ => rfl]
  simp [one]

/-- The first operand of the rerandomization tuple reconstructs the output before the round. -/
theorem RerandNew.total_first (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (live : AllLive D st') (g : ℕ) :
    total D st' (fun a T => ((a.tuples[n₀]?).map (·.x T g)).getD 0) =
      total D st (fun a T => a.pending.1 T g) := by
  have h := total_add D st' st (fun a T => ((a.tuples[n₀]?).map (·.x T g)).getD 0)
    (fun a T => a.pending.1 T g) (fun _ => 0) live (new.allLive live)
    (fun i _ T _ a' x ha' hx => by
      obtain ⟨_, x', rz, inbox, hx', rfl⟩ := new i a' ha'
      obtain rfl := Option.some.inj (hx.symm.trans hx')
      rw [← (old i x hx).2.2.1, rerandState_tuples_last]
      simp)
  simpa using h

/-- The product of the rerandomization tuple reconstructs the output after the round. -/
theorem RerandNew.total_last (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (live : AllLive D st') (g : ℕ) :
    total D st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0) =
      total D st' (fun a T => a.pending.1 T g) := by
  have h := total_add D st' st' (fun a T => ((a.tuples[n₀]?).map (·.z T g)).getD 0)
    (fun a T => a.pending.1 T g) (fun _ => 0) live live
    (fun i _ T _ a' b' ha' hb' => by
      obtain rfl := Option.some.inj (ha'.symm.trans hb')
      obtain ⟨_, x, rz, inbox, hx, rfl⟩ := new i a' ha'
      rw [← (old i x hx).2.2.1, rerandState_tuples_last]
      simp [rerandState])
  simpa using h

/-- In a clean cut after `rerand`, the output sharing after has the value of the output sharing
before. -/
theorem RerandNew.correct (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    (corrupt : ∀ i ∈ D.1, st i = none) {s : Sym} (hst : s.stage = .selected)
    {wires : List (List Bit)} {pending : List Bit} (h : Correct D st s wires pending) :
    Correct D st' { s with stage := .rerandomized } wires pending := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  intro cl'
  obtain ⟨hw, hp, hlen, hcopy⟩ := h (new.clean old corrupt cl')
  refine ⟨fun k w => ?_, fun _ g => ?_, hlen, fun k T a hk ha => ?_⟩
  · rw [new.keep cl'.1 _ fun _ _ _ _ _ _ => rfl]
    exact hw k w
  · have d := cl'.2.2.2 n₀ g
    unfold deviation at d
    rw [new.total_one old cl'.1, new.total_first old cl'.1, new.total_last old cl'.1,
      hp (Or.inl hst) g] at d
    linear_combination d - two (pending.getD g 0)
  · cases hi : supplier D T with
    | none => simp [hi] at ha
    | some i =>
      simp only [hi, Option.bind_some] at ha
      obtain ⟨_, x, rz, inbox, hx, rfl⟩ := new i a ha
      exact hcopy k T x hk (by simp only [hi, Option.bind_some]; exact hx)

/-- No tuple comes after the tuple of `rerand`. -/
theorem RerandNew.deviation_gt (new : RerandNew hash K D st st') (old : RerandOld st count n₀)
    {k : ℕ} (hk : n₀ < k) (g : ℕ) : deviation D st' k g = 0 := by
  have zero : ∀ (F : Tuple C → C.Term → Bit),
      total D st' (fun a T => ((a.tuples[k]?).map (F · T)).getD 0) = 0 := fun F =>
    total_eq_zero D st' fun j a' ha' T => by
      obtain ⟨_, x, rz, inbox, hx, rfl⟩ := new j a' ha'
      rw [rerandState_tuples_gt hash K x rz inbox (by rw [(old j x hx).2.2.1]; exact hk)]
      rfl
  unfold deviation
  rw [zero, zero, zero]
  ring

end OneRun

/-- The offsets vanish past the end of the output sharing. -/
theorem offSum_le (D : Coalition C) {stL stR : C.Party → Option (ExecState C P)} {count n₀ : ℕ}
    (oldL : RerandOld stL count n₀) (oldR : RerandOld stR count n₀) {g : ℕ} (hg : count ≤ g) :
    offSum K D stL stR g = 0 := by
  unfold offSum
  refine Finset.sum_eq_zero fun T _ => ?_
  unfold offOf
  cases hL : stL (K.owner T) with
  | none => rfl
  | some x =>
    cases hR : stR (K.owner T) with
    | none => rfl
    | some y =>
      simp only
      rw [(oldL _ x hL).2.2.2 T g hg, (oldR _ y hR).2.2.2 T g hg, add_zero]

end State

end ThresholdLeanXmss.Mpc

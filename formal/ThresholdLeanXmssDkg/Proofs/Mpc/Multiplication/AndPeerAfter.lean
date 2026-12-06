module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndPeer

/-!
# The relation after `and` in the peer mode

The new copies of the two runs, the clauses of `Related` after the round, and the contract.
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

section Copies

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- With the pads of the peer mode, the new copy of an honest operator differs in the two runs by
`dvSum` at the first lacked term, and it is the same at each other term. -/
private theorem peerZ_delta (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (peerPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent : C.Party → C.Party → Option (Msg E))
    (full : ∀ k, k ∉ R.D.1 → (a.1 k).isSome)
    {j : C.Party} (hj : j ∉ R.D.1)
    {xa xb : ExecState C P} (ha : cL.1.2 j = some xa) (hb : cR.1.2 j = some xb)
    {rzL rzR : PrssOutput C Bit} (hL : a.1 j = some rzL) (hR : b.1 j = some rzR)
    (T : C.Term) (g : ℕ) :
    peerZ (hiddenHash real R.D) K xa rzL (peerInbox real K R.D cL.1.2 a.1 sent j) T g =
      peerZ (hiddenHash real R.D) K xb rzR (peerInbox real K R.D cR.1.2 b.1 sent j) T g +
      (if j ∈ C.holders T ∧ g < (layerGates s.circuits s.layers).length ∧
          lackedTerm R.D.1 = some T then dvSum K R.D cL.1.2 cR.1.2 g else 0) := by
  have st := rel.andStates real R ha hb
  have uAdd : ∀ k xk yk rk rk', k ∉ R.D.1 → cL.1.2 k = some xk → cR.1.2 k = some yk →
      a.1 k = some rk → b.1 k = some rk' → g < (layerGates s.circuits s.layers).length →
      peerU K xk rk g = peerU K yk rk' g +
        if lackedTerm R.D.1 = some (K.filled k) then dvSum K R.D cL.1.2 cR.1.2 g else 0 := by
    intro k xk yk rk rk' hk hxk hyk hrk hrk' hg
    have stk := rel.andStates real R hxk hyk
    exact peerU_add K R.D cL.1.2 cR.1.2 k hk xk yk hxk hyk stk.selfL stk.selfR _ rk rk'
      ((hab.1 k).2.2 rk rk' hrk hrk') g hg (fun hl => congrFun (andV_congr K
        (stk.selfL.trans stk.selfR.symm) stk.gates fun T _ =>
          (stk.known T (known_of_none hl T)).1) g)
  unfold peerZ
  rw [st.selfL, st.selfR, st.countL, st.countR]
  by_cases hc : j ∉ C.holders T ∨ (layerGates s.circuits s.layers).length ≤ g
  · have no : ¬ (j ∈ C.holders T ∧ g < (layerGates s.circuits s.layers).length ∧
        lackedTerm R.D.1 = some T) := by
      rintro ⟨h1, h2, _⟩
      rcases hc with hc | hc
      · exact hc h1
      · omega
    simp only [hc, ite_true, no, ite_false, add_zero]
  · have held : j ∈ C.holders T := by
      by_contra no
      exact hc (Or.inl no)
    have hg : g < (layerGates s.circuits s.layers).length := by
      by_contra no
      exact hc (Or.inr (by omega))
    have hcount : ¬ (layerGates s.circuits s.layers).length ≤ g := by omega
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
      by_cases hk : k₀ = j
      · rw [ite_eq_left hk, ite_eq_left hk]
        subst hk
        rw [uAdd _ xa xb rzL rzR hj ha hb hL hR hg, hk₀]
      · rw [ite_eq_right hk, ite_eq_right hk]
        by_cases hkD : k₀ ∈ R.D.1
        · have knownT : KnownTo R.D.1 T := ⟨k₀, hkD, hk₀ ▸ K.filled_held k₀⟩
          have ne : lackedTerm R.D.1 ≠ some T := fun e => lackedTerm_not_known e knownT
          rw [ite_eq_right ne, add_zero, peerInbox_corrupt hkD, peerInbox_corrupt hkD]
        · obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.1 (full k₀ hkD)
          obtain ⟨xk, yk, rk', hxk, hyk, hrk', _⟩ := and_stOf real R rel hab hrk
          have stk := rel.andStates real R hxk hyk
          have send : j ≠ k₀ ∧ j ∈ C.holders (K.filled k₀) := ⟨Ne.symm hk, hk₀ ▸ held⟩
          have bitL : (bitCodec (E := E) (hiddenHash real R.D)).unpack
              (peerInbox real K R.D cL.1.2 a.1 sent j k₀) g = peerU K xk rk g := by
            rw [peerInbox_honest hkD hxk hrk]
            unfold peerOut
            rw [stk.selfL, stk.countL, ite_eq_left send]
            exact vector_getD hg _
          have bitR : (bitCodec (E := E) (hiddenHash real R.D)).unpack
              (peerInbox real K R.D cR.1.2 b.1 sent j k₀) g = peerU K yk rk' g := by
            rw [peerInbox_honest hkD hyk hrk']
            unfold peerOut
            rw [stk.selfR, stk.countR, ite_eq_left send]
            exact vector_getD hg _
          rw [bitL, bitR, uAdd k₀ xk yk rk rk' hkD hxk hyk hrk hrk' hg, hk₀]
    · simp only [hf, ite_false]
      rw [((hab.1 j).2.2 rzL rzR hL hR).1 T g, padTerm_peerPad]
      simp [held, hg, hf]

/-- The clause `known` after the round of the peer mode. -/
private theorem peer_known (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (peerPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent : C.Party → C.Party → Option (Msg E)) (i : C.Party) (a' b' : ExecState C P)
    (ha' : peerNew real K R.D cL.1.2 a.1 sent i = some a')
    (hb' : peerNew real K R.D cR.1.2 b.1 sent i = some b') (T : C.Term) (hT : KnownTo R.D.1 T) :
    SameAt T a' b' := by
  have full := peerNew_full ha'
  obtain ⟨hi, x, rz, hx, hr, _, rfl⟩ := peerNew_some ha'
  obtain ⟨_, y, rz', hy, hr', _, rfl⟩ := peerNew_some hb'
  have st := rel.andStates real R hx hy
  refine sameAt_andState _ K (st.known T hT) (by rw [st.selfL, st.selfR]) st.gates _ _ _ ?_
  funext g
  rw [peerZ_delta real K R rel hab sent full hi hx hy hr hr' T g]
  have ne : lackedTerm R.D.1 ≠ some T := fun e => lackedTerm_not_known e hT
  simp [ne]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Holders of a hidden term get the same product copy from the honest filler or from the cached
term stream. -/
theorem peerZ_same (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent : C.Party → C.Party → Option (Msg E))
    (seeds : C.Term → Seed) (ρ : ℕ) (cache : (StreamInput C →ₒ Bit).QueryCache)
    (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G)
    (stOf : ∀ k r, rs k = some r → (st k).isSome)
    (full : ∀ k, k ∉ D.1 → (rs k).isSome)
    (record : ∀ k rz, rs k = some rz → ∀ T, k ∈ C.holders T → Hidden D (.term T) →
      ∀ g < G.length, cache (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (i j : C.Party) (xi xj : ExecState C P) (rzi rzj : PrssOutput C Bit)
    (hxi : st i = some xi) (hxj : st j = some xj) (hri : rs i = some rzi)
    (hrj : rs j = some rzj) (T : C.Term) (hT : ¬ KnownTo D.1 T) (hiT : i ∈ C.holders T)
    (hjT : j ∈ C.holders T) :
    peerZ (hiddenHash real D) K xi rzi (peerInbox real K D st rs sent i) T =
      peerZ (hiddenHash real D) K xj rzj (peerInbox real K D st rs sent j) T := by
  have count : ∀ k x, st k = some x → Mpc.andCount x = G.length := fun k x hx => by
    unfold Mpc.andCount
    rw [(self k x hx).2]
  funext g
  unfold peerZ
  rw [(self i xi hxi).1, count i xi hxi, (self j xj hxj).1, count j xj hxj]
  by_cases hg : G.length ≤ g
  · simp [hg]
  have hiT' : ¬ (i ∉ C.holders T ∨ G.length ≤ g) := by simp [hiT, hg]
  have hjT' : ¬ (j ∉ C.holders T ∨ G.length ≤ g) := by simp [hjT, hg]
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
    obtain ⟨rk, hrk⟩ := Option.isSome_iff_exists.1 (full k₀ honest)
    obtain ⟨xk, hxk⟩ := Option.isSome_iff_exists.1 (stOf k₀ rk hrk)
    have val : ∀ (l : C.Party) (xl : ExecState C P) (rzl : PrssOutput C Bit), st l = some xl →
        rs l = some rzl → l ∈ C.holders T →
        (if k₀ = l then peerU K xl rzl g else
          (bitCodec (E := E) (hiddenHash real D)).unpack (peerInbox real K D st rs sent l k₀) g) =
          peerU K xk rk g := by
      intro l xl rzl hxl hrl hl
      by_cases e : k₀ = l
      · subst e
        obtain rfl := Option.some.inj (hxk.symm.trans hxl)
        obtain rfl := Option.some.inj (hrk.symm.trans hrl)
        exact ite_eq_left rfl
      · rw [ite_eq_right e, peerInbox_honest honest hxk hrk]
        unfold peerOut
        have send : l ≠ xk.ctx.self ∧ l ∈ C.holders (K.filled xk.ctx.self) := by
          rw [(self k₀ xk hxk).1]
          exact ⟨Ne.symm e, hk₀ ▸ hl⟩
        rw [ite_eq_left send, count k₀ xk hxk]
        exact vector_getD (by omega) _
    rw [ite_eq_left hf, ite_eq_left hf, single, Finset.sum_singleton, Finset.sum_singleton,
      val i xi rzi hxi hri hiT, val j xj rzj hxj hrj hjT]
  · rw [ite_eq_right hf, ite_eq_right hf]
    have e1 := record i rzi hri T hiT hT g (by omega)
    have e2 := record j rzj hrj T hjT hT g (by omega)
    rw [e1] at e2
    exact Option.some.inj e2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In one run, the holders of a term that the coalition lacks have the same copies after `and`
in the peer mode. -/
private theorem peerNew_lacked (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent : C.Party → C.Party → Option (Msg E))
    (seeds : C.Term → Seed) (ρ : ℕ) (cache : (StreamInput C →ₒ Bit).QueryCache)
    (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G)
    (stOf : ∀ k r, rs k = some r → (st k).isSome)
    (record : ∀ k rz, rs k = some rz → ∀ T, k ∈ C.holders T → Hidden D (.term T) →
      ∀ g < G.length, cache (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (old : ∀ i j a b, st i = some a → st j = some b → ∀ T, ¬ KnownTo D.1 T →
      i ∈ C.holders T → j ∈ C.holders T → SameAt T a b) :
    ∀ i j a' b', peerNew real K D st rs sent i = some a' →
      peerNew real K D st rs sent j = some b' → ∀ T, ¬ KnownTo D.1 T →
      i ∈ C.holders T → j ∈ C.holders T → SameAt T a' b' := by
  intro i j a' b' ha' hb' T hT hiT hjT
  have full := peerNew_full ha'
  obtain ⟨_, x, rz, hx, hr, _, rfl⟩ := peerNew_some ha'
  obtain ⟨_, x', rz', hx', hr', _, rfl⟩ := peerNew_some hb'
  refine sameAt_andState _ K (old i j x x' hx hx' T hT hiT hjT)
    (by rw [(self i x hx).1, (self j x' hx').1]; exact ⟨fun _ => hjT, fun _ => hiT⟩)
    (by rw [(self i x hx).2, (self j x' hx').2]) _ _ _ ?_
  exact peerZ_same real K D st rs sent seeds ρ cache G self stOf full record i j x x' rz rz'
    hx hx' hr hr' T hT hiT hjT

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In one run, two holders of a term with equal views have the same copies after `and` in the
peer mode. -/
private theorem peerNew_recorded (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent : C.Party → C.Party → Option (Msg E))
    (G : List (ℕ × Affine × Affine)) (h : RecordedCopies st)
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G)
    (lengths : ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length)
    (agree : HoldersAgree G.length rs) :
    RecordedCopies (peerNew real K D st rs sent) :=
  recordedCopies_and (hiddenHash real D) K .peer h (fun k x hx => (self k x hx).1) lengths
    (fun i j x y hx hy => (self i x hx).2.trans (self j y hy).2.symm)
    (fun i j a' b' ha' hb' => by
      obtain ⟨_, x, rz, hx, hr, _, rfl⟩ := peerNew_some ha'
      obtain ⟨_, y, rz', hy, hr', _, rfl⟩ := peerNew_some hb'
      have cx : Mpc.andCount x = G.length := by
        unfold Mpc.andCount
        rw [(self i x hx).2]
      have cy : Mpc.andCount y = G.length := by
        unfold Mpc.andCount
        rw [(self j y hy).2]
      refine ⟨x, y, _, _, hx, hy, rfl, rfl, fun T hiT hjT g hg => ?_⟩
      exact peerZ_unrecorded (hiddenHash real D) K _ _ (by rw [(self i x hx).1]; exact hiT)
        (by rw [(self j y hy).1]; exact hjT) (cx.trans cy.symm)
        (fun g hg => agree i j rz rz' hr hr' T hiT hjT g (cx ▸ hg)) g hg)

/-- The same honest operators have a state after the round of the peer mode. -/
private theorem peer_live (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C} {pad : KeyName C → ℕ → Bit}
    {N : ℕ} (hab : DrawsMid R pad (R.label pre) N cL cR a b)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    (peerNew real K R.D cL.1.2 a.1 sent j).isSome =
      (peerNew real K R.D cR.1.2 b.1 sent j).isSome := by
  have test : (C.parties.any fun k => Msg.isAbort (peerInbox real K R.D cL.1.2 a.1 sent j k)) =
      (C.parties.any fun k => Msg.isAbort (peerInbox real K R.D cR.1.2 b.1 sent j k)) := by
    congr 1
    funext k
    by_cases hk : k ∈ R.D.1
    · rw [peerInbox_corrupt hk, peerInbox_corrupt hk]
    · cases hkL : a.1 k with
      | none =>
        rw [peerInbox_abort hk hkL, peerInbox_abort hk ((hab.1 k).2.1.2 hkL)]
      | some rk =>
        obtain ⟨xk, yk, rk', hxk, hyk, hrk', _⟩ := and_stOf real R rel hab hkL
        rw [peerInbox_honest hk hxk hkL, peerInbox_honest hk hyk hrk', peerOut_isAbort,
          peerOut_isAbort]
  cases hL : peerNew real K R.D cL.1.2 a.1 sent j with
  | none =>
    cases hR : peerNew real K R.D cR.1.2 b.1 sent j with
    | none => rfl
    | some b' =>
      obtain ⟨hj, y, rz', hy, hr', ab, _⟩ := peerNew_some hR
      obtain ⟨rz, hr⟩ := Option.ne_none_iff_exists'.1 fun e => by
        rw [(hab.1 j).2.1.2 e] at hr'
        cases hr'
      obtain ⟨xa, _, _, hxa, _⟩ := and_stOf real R rel hab hr
      rw [peerNew_of hj hxa hr (test.trans ab)] at hL
      cases hL
  | some a' =>
    obtain ⟨hj, x, rz, hx, hr, ab, _⟩ := peerNew_some hL
    obtain ⟨_, yb, rzR, _, hyb, hrR, _⟩ := and_stOf real R rel hab hr
    rw [peerNew_of hj hyb hrR (test.symm.trans ab)]
    rfl

end Copies

section DeviationsClause

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The clause `deviations` after the round of the peer mode. -/
private theorem peer_deviations (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (peerPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent : C.Party → C.Party → Option (Msg E))
    (hlive : AllLive R.D (peerNew real K R.D cL.1.2 a.1 sent))
    (hns : NoSplit (peerNew real K R.D cL.1.2 a.1 sent)) (k g : ℕ) :
    deviation R.D (peerNew real K R.D cL.1.2 a.1 sent) k g =
      deviation R.D (peerNew real K R.D cR.1.2 b.1 sent) k g := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  obtain ⟨i₀, hi₀⟩ := exists_honest R.D
  obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (hlive i₀ hi₀)
  have full := peerNew_full ha₀
  have liveR : AllLive R.D (peerNew real K R.D cR.1.2 b.1 sent) := fun i hi =>
    (peer_live real K R rel hab sent i) ▸ hlive i hi
  have liveL0 : AllLive R.D cL.1.2 := fun j hj => by
    obtain ⟨rz, hr⟩ := Option.isSome_iff_exists.1 (full j hj)
    obtain ⟨x, _, _, hx, _⟩ := and_stOf real R rel hab hr
    simp [hx]
  have liveR0 : AllLive R.D cR.1.2 := fun j hj => by
    obtain ⟨rz, hr⟩ := Option.isSome_iff_exists.1 (full j hj)
    obtain ⟨_, y, _, _, hy, _⟩ := and_stOf real R rel hab hr
    simp [hy]
  have newL : ∀ j a', peerNew real K R.D cL.1.2 a.1 sent j = some a' → ∃ x rz,
      cL.1.2 j = some x ∧ a.1 j = some rz ∧
      a' = andState (hiddenHash real R.D) K .peer x (peerZ (hiddenHash real R.D) K x rz
        (peerInbox real K R.D cL.1.2 a.1 sent j)) := by
    intro j a' h
    obtain ⟨_, x, rz, hx, hr, _, rfl⟩ := peerNew_some h
    exact ⟨x, rz, hx, hr, rfl⟩
  have newR : ∀ j b', peerNew real K R.D cR.1.2 b.1 sent j = some b' → ∃ y rz,
      cR.1.2 j = some y ∧ b.1 j = some rz ∧
      b' = andState (hiddenHash real R.D) K .peer y (peerZ (hiddenHash real R.D) K y rz
        (peerInbox real K R.D cR.1.2 b.1 sent j)) := by
    intro j b' h
    obtain ⟨_, y, rz, hy, hr, _, rfl⟩ := peerNew_some h
    exact ⟨y, rz, hy, hr, rfl⟩
  have lenL : ∀ j x, cL.1.2 j = some x → x.tuples.length = s.tupleCounts.length := fun j x hx => by
    have := congrArg List.length (rel.scheduleL j x hx).2.2.2.2.1
    simpa using this
  have lenR : ∀ j x, cR.1.2 j = some x → x.tuples.length = s.tupleCounts.length := fun j x hx => by
    have := congrArg List.length (rel.scheduleR j x hx).2.2.2.2.1
    simpa using this
  have selfL : ∀ j x, cL.1.2 j = some x → x.ctx.self = j := fun j x hx => by
    rw [(rel.scheduleL j x hx).1]; rfl
  have honestL : ∀ j x, cL.1.2 j = some x → j ∉ R.D.1 := fun j x hx m => by
    rw [(rel.corrupt j m).1] at hx; cases hx
  have honestR : ∀ j x, cR.1.2 j = some x → j ∉ R.D.1 := fun j x hx m => by
    rw [(rel.corrupt j m).2] at hx; cases hx
  have nsL : NoSplit cL.1.2 := fun i j x y hx hy T hiT hjT => by
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (hlive i (honestL i x hx))
    obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.1 (hlive j (honestL j y hy))
    have e := hns i j a' b' ha' hb' T hiT hjT
    obtain ⟨x', _, hx', _, rfl⟩ := newL i a' ha'
    obtain ⟨y', _, hy', _, rfl⟩ := newL j b' hb'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    rw [hy] at hy'
    obtain rfl := Option.some.inj hy'
    exact SameAt.of_and _ K e (by rw [selfL i x hx]; exact hiT) (by rw [selfL j y hy]; exact hjT)
      (by rw [lenL i x hx, lenL j y hy])
      (by rw [(rel.scheduleL i x hx).andGates, (rel.scheduleL j y hy).andGates])
  rcases lt_trichotomy k s.tupleCounts.length with hk | rfl | hk
  · have stepL : ∀ f : Tuple C → C.Term → Bit,
        total R.D (peerNew real K R.D cL.1.2 a.1 sent)
          (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) =
        total R.D cL.1.2 (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) := fun f => by
      have := total_add R.D _ _ (fun a T => ((a.tuples[k]?).map (f · T)).getD 0)
        (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) (fun _ => 0) hlive liveL0
        (fun i _ T _ a' x ha' hx => by
          obtain ⟨x', rz, hx', _, rfl⟩ := newL i a' ha'
          rw [hx] at hx'
          obtain rfl := Option.some.inj hx'
          rw [andState_tuples_lt K _ (by rw [lenL i x hx]; exact hk), add_zero])
      simpa using this
    have stepR : ∀ f : Tuple C → C.Term → Bit,
        total R.D (peerNew real K R.D cR.1.2 b.1 sent)
          (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) =
        total R.D cR.1.2 (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) := fun f => by
      have := total_add R.D _ _ (fun a T => ((a.tuples[k]?).map (f · T)).getD 0)
        (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) (fun _ => 0) liveR liveR0
        (fun i _ T _ b' y hb' hy => by
          obtain ⟨y', rz, hy', _, rfl⟩ := newR i b' hb'
          rw [hy] at hy'
          obtain rfl := Option.some.inj hy'
          rw [andState_tuples_lt K _ (by rw [lenR i y hy]; exact hk), add_zero])
      simpa using this
    have old := rel.deviations liveL0 nsL k g
    unfold deviation at old ⊢
    rw [stepL (fun τ T => τ.z T g), stepL (fun τ T => τ.x T g), stepL (fun τ T => τ.y T g),
      stepR (fun τ T => τ.z T g), stepR (fun τ T => τ.x T g), stepR (fun τ T => τ.y T g)]
    exact old
  · have N := (layerGates s.circuits s.layers).length
    have tupL : ∀ i a' x, peerNew real K R.D cL.1.2 a.1 sent i = some a' →
        cL.1.2 i = some x → ∃ rz, a.1 i = some rz ∧ a'.tuples[s.tupleCounts.length]? =
          some ⟨andX K x, andY K x, peerZ (hiddenHash real R.D) K x rz
            (peerInbox real K R.D cL.1.2 a.1 sent i), Mpc.andCount x, .peer⟩ := by
      intro i a' x ha' hx
      obtain ⟨x', rz, hx', hr, rfl⟩ := newL i a' ha'
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      exact ⟨rz, hr, andState_tuples_at K _ (lenL i _ hx)⟩
    have tupR : ∀ i b' y, peerNew real K R.D cR.1.2 b.1 sent i = some b' →
        cR.1.2 i = some y → ∃ rz, b.1 i = some rz ∧ b'.tuples[s.tupleCounts.length]? =
          some ⟨andX K y, andY K y, peerZ (hiddenHash real R.D) K y rz
            (peerInbox real K R.D cR.1.2 b.1 sent i), Mpc.andCount y, .peer⟩ := by
      intro i b' y hb' hy
      obtain ⟨y', rz, hy', hr, rfl⟩ := newR i b' hb'
      rw [hy] at hy'
      obtain rfl := Option.some.inj hy'
      exact ⟨rz, hr, andState_tuples_at K _ (lenR i _ hy)⟩
    have eXL : total R.D (peerNew real K R.D cL.1.2 a.1 sent)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0) =
        total R.D cL.1.2 (fun x T => andX K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0)
        (fun x T => andX K x T g) (fun _ => 0) hlive liveL0 (fun i _ T _ a' x ha' hx => by
          obtain ⟨rz, _, e⟩ := tupL i a' x ha' hx
          rw [e]
          simp)
      simpa using this
    have eYL : total R.D (peerNew real K R.D cL.1.2 a.1 sent)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.y T g)).getD 0) =
        total R.D cL.1.2 (fun x T => andY K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.y T g)).getD 0)
        (fun x T => andY K x T g) (fun _ => 0) hlive liveL0 (fun i _ T _ a' x ha' hx => by
          obtain ⟨rz, _, e⟩ := tupL i a' x ha' hx
          rw [e]
          simp)
      simpa using this
    have eXR : total R.D (peerNew real K R.D cR.1.2 b.1 sent)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0) =
        total R.D cR.1.2 (fun x T => andX K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0)
        (fun x T => andX K x T g) (fun _ => 0) liveR liveR0 (fun i _ T _ b' y hb' hy => by
          obtain ⟨rz, _, e⟩ := tupR i b' y hb' hy
          rw [e]
          simp)
      simpa using this
    have eYR : total R.D (peerNew real K R.D cR.1.2 b.1 sent)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.y T g)).getD 0) =
        total R.D cR.1.2 (fun x T => andY K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.y T g)).getD 0)
        (fun x T => andY K x T g) (fun _ => 0) liveR liveR0 (fun i _ T _ b' y hb' hy => by
          obtain ⟨rz, _, e⟩ := tupR i b' y hb' hy
          rw [e]
          simp)
      simpa using this
    have selfR : ∀ j x, cR.1.2 j = some x → x.ctx.self = j := fun j x hx => by
      rw [(rel.scheduleR j x hx).1]; rfl
    have dvZero : (∀ i xa xb, cL.1.2 i = some xa → cR.1.2 i = some xb →
        andV K xa g = andV K xb g) → dvSum K R.D cL.1.2 cR.1.2 g = 0 := by
      intro h
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.1 (liveL0 i (Finset.mem_filter.1 hi).2)
      obtain ⟨xb, hxb⟩ := Option.isSome_iff_exists.1 (liveR0 i (Finset.mem_filter.1 hi).2)
      simp only [dvOf, hxa, hxb]
      rw [h i xa xb hxa hxb]
      exact two _
    have dvNone : lackedTerm R.D.1 = none → dvSum K R.D cL.1.2 cR.1.2 g = 0 := fun hl =>
      dvZero fun i xa xb hxa hxb => by
        have st := rel.andStates real R hxa hxb
        exact congrFun (andV_congr K (st.selfL.trans st.selfR.symm) st.gates
          fun T _ => (st.known T (known_of_none hl T)).1) g
    have dvGe : (layerGates s.circuits s.layers).length ≤ g →
        dvSum K R.D cL.1.2 cR.1.2 g = 0 := fun hg =>
      dvZero fun i xa xb hxa hxb => by
        rw [andV_ge K (by rw [(rel.scheduleL i xa hxa).andCount]; exact hg),
          andV_ge K (by rw [(rel.scheduleR i xb hxb).andCount]; exact hg)]
    have selfGatesL : ∀ k x, cL.1.2 k = some x →
        x.ctx.self = k ∧ andGates x = layerGates s.circuits s.layers := fun k x hx =>
      ⟨selfL k x hx, (rel.scheduleL k x hx).andGates⟩
    have selfGatesR : ∀ k x, cR.1.2 k = some x →
        x.ctx.self = k ∧ andGates x = layerGates s.circuits s.layers := fun k x hx =>
      ⟨selfR k x hx, (rel.scheduleR k x hx).andGates⟩
    have eZ := total_add R.D (peerNew real K R.D cL.1.2 a.1 sent)
      (peerNew real K R.D cR.1.2 b.1 sent)
      (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.z T g)).getD 0)
      (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.z T g)).getD 0)
      (fun T => if lackedTerm R.D.1 = some T then dvSum K R.D cL.1.2 cR.1.2 g else 0) hlive liveR
      (fun i hi T hiT a' b' ha' hb' => by
        obtain ⟨x, _, hx, _, _⟩ := newL i a' ha'
        obtain ⟨y, _, hy, _, _⟩ := newR i b' hb'
        obtain ⟨rzL, hrL, eL⟩ := tupL i a' x ha' hx
        obtain ⟨rzR, hrR, eR⟩ := tupR i b' y hb' hy
        rw [eL, eR]
        simp only [Option.map_some, Option.getD_some]
        rw [peerZ_delta real K R rel hab sent full hi hx hy hrL hrR T g]
        by_cases hg : g < (layerGates s.circuits s.layers).length
        · simp [hiT, hg]
        · simp [hg, dvGe (by omega)])
    have sumc : ∑ T, (if lackedTerm R.D.1 = some T then dvSum K R.D cL.1.2 cR.1.2 g else 0) =
        dvSum K R.D cL.1.2 cR.1.2 g := by
      cases hl : lackedTerm R.D.1 with
      | none => simp [dvNone hl]
      | some T₀ => simp
    have blocksR : ∀ i j x y, cR.1.2 i = some x → cR.1.2 j = some y → ∀ T, i ∈ C.holders T →
        j ∈ C.holders T → x.blocks.map (· T) = y.blocks.map (· T) := by
      intro i j x y hx hy T hiT hjT
      by_cases hT : KnownTo R.D.1 T
      · obtain ⟨xi, hxi⟩ := Option.isSome_iff_exists.1 (liveL0 i (honestR i x hx))
        obtain ⟨xj, hxj⟩ := Option.isSome_iff_exists.1 (liveL0 j (honestR j y hy))
        exact (rel.known i xi x hxi hx T hT).1.symm.trans
          ((nsL i j xi xj hxi hxj T hiT hjT).1.trans (rel.known j xj y hxj hy T hT).1)
      · exact (rel.lackedR i j x y hx hy T hT hiT hjT).1
    have supL : ∀ (T : C.Term) (i : C.Party) (x : ExecState C P), i ∉ R.D.1 → i ∈ C.holders T →
        cL.1.2 i = some x →
        ((((supplier R.D T).bind cL.1.2).map fun x => andX K x T g).getD 0) = andX K x T g ∧
        ((((supplier R.D T).bind cL.1.2).map fun x => andY K x T g).getD 0) = andY K x T g := by
      intro T i x hi hiT hx
      obtain ⟨s0, hs0⟩ := supplier_some R.D T
      obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (liveL0 s0 (supplier_honest hs0))
      simp only [hs0, Option.bind_some, hxs, Option.map_some, Option.getD_some]
      have gates : andGates xs = andGates x := by
        rw [(rel.scheduleL s0 xs hxs).andGates, (rel.scheduleL i x hx).andGates]
      have bl := (nsL s0 i xs x hxs hx T (supplier_holds hs0) hiT).1
      exact ⟨congrFun (andX_congr K gates bl) g, congrFun (andY_congr K gates bl) g⟩
    have supR : ∀ (T : C.Term) (i : C.Party) (x : ExecState C P), i ∉ R.D.1 → i ∈ C.holders T →
        cR.1.2 i = some x →
        ((((supplier R.D T).bind cR.1.2).map fun x => andX K x T g).getD 0) = andX K x T g ∧
        ((((supplier R.D T).bind cR.1.2).map fun x => andY K x T g).getD 0) = andY K x T g := by
      intro T i x hi hiT hx
      obtain ⟨s0, hs0⟩ := supplier_some R.D T
      obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (liveR0 s0 (supplier_honest hs0))
      simp only [hs0, Option.bind_some, hxs, Option.map_some, Option.getD_some]
      have gates : andGates xs = andGates x := by
        rw [(rel.scheduleR s0 xs hxs).andGates, (rel.scheduleR i x hx).andGates]
      have bl := blocksR s0 i xs x hxs hx T (supplier_holds hs0) hiT
      exact ⟨congrFun (andX_congr K gates bl) g, congrFun (andY_congr K gates bl) g⟩
    have knownXY : ∀ T, KnownTo R.D.1 T →
        ((((supplier R.D T).bind cL.1.2).map fun x => andX K x T g).getD 0) =
          ((((supplier R.D T).bind cR.1.2).map fun x => andX K x T g).getD 0) ∧
        ((((supplier R.D T).bind cL.1.2).map fun x => andY K x T g).getD 0) =
          ((((supplier R.D T).bind cR.1.2).map fun x => andY K x T g).getD 0) := by
      intro T hT
      obtain ⟨s0, hs0⟩ := supplier_some R.D T
      obtain ⟨xs, hxs⟩ := Option.isSome_iff_exists.1 (liveL0 s0 (supplier_honest hs0))
      obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (liveR0 s0 (supplier_honest hs0))
      simp only [hs0, Option.bind_some, hxs, hys, Option.map_some, Option.getD_some]
      have st := rel.andStates real R hxs hys
      exact ⟨congrFun (andX_congr K st.gates (st.known T hT).1) g,
        congrFun (andY_congr K st.gates (st.known T hT).1) g⟩
    have partA : total R.D cL.1.2 (fun x T => andX K x T g) *
          total R.D cL.1.2 (fun x T => andY K x T g) +
        total R.D cR.1.2 (fun x T => andX K x T g) *
          total R.D cR.1.2 (fun x T => andY K x T g) = dvSum K R.D cL.1.2 cR.1.2 g := by
      unfold total
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
        ← Fintype.sum_prod_type', ← Finset.sum_add_distrib, sum_pairs K, dvSum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ R.D.1
      · rw [ite_eq_right (not_not.2 hi)]
        refine Finset.sum_eq_zero fun AB hAB => ?_
        obtain ⟨h1, h2⟩ := K.pairs_held i AB hAB
        rw [(knownXY AB.1 ⟨i, hi, h1⟩).1, (knownXY AB.2 ⟨i, hi, h2⟩).2]
        exact two _
      · rw [ite_eq_left hi]
        obtain ⟨xa, hxa⟩ := Option.isSome_iff_exists.1 (liveL0 i hi)
        obtain ⟨xb, hxb⟩ := Option.isSome_iff_exists.1 (liveR0 i hi)
        simp only [dvOf, hxa, hxb]
        unfold andV mulRep
        rw [selfL i xa hxa, selfR i xb hxb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun AB hAB => ?_
        obtain ⟨h1, h2⟩ := K.pairs_held i AB hAB
        rw [(supL AB.1 i xa hi h1 hxa).1, (supL AB.2 i xa hi h2 hxa).2,
          (supR AB.1 i xb hi h1 hxb).1, (supR AB.2 i xb hi h2 hxb).2]
    unfold deviation
    rw [eZ, eXL, eYL, eXR, eYR, sumc]
    linear_combination partA + two (dvSum K R.D cL.1.2 cR.1.2 g) -
      two (total R.D cR.1.2 (fun x T => andX K x T g) * total R.D cR.1.2 (fun x T => andY K x T g))
  · have step : ∀ f : Tuple C → C.Term → Bit,
        total R.D (peerNew real K R.D cL.1.2 a.1 sent)
          (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) =
        total R.D (peerNew real K R.D cR.1.2 b.1 sent)
          (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) := fun f => by
      have := total_add R.D _ _ (fun a T => ((a.tuples[k]?).map (f · T)).getD 0)
        (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) (fun _ => 0) hlive liveR
        (fun i _ T _ a' b' ha' hb' => by
          obtain ⟨x, _, hx, _, rfl⟩ := newL i a' ha'
          obtain ⟨y, _, hy, _, rfl⟩ := newR i b' hb'
          rw [andState_tuples_gt K _ (by rw [lenL i x hx]; exact hk),
            andState_tuples_gt K _ (by rw [lenR i y hy]; exact hk)]
          simp)
      simpa using this
    unfold deviation
    rw [step (fun τ T => τ.z T g), step (fun τ T => τ.x T g), step (fun τ T => τ.y T g)]

end DeviationsClause

section Assemble

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The relation after the round of `and` in the peer mode. -/
private theorem peerAfter : PeerAfter real K P := by
  intro R σ pre s cL cR hsym hst hd rel a b hab agreeL agreeR state' sent h' hle
  have label := R.label_and_lt hsym hd
  obtain ⟨full₀, c1, c2, c3⟩ := rel.clear
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  have leL : cL.2 ≤ (h', a.2.2) := ⟨hab.1.2.leL.1.trans hle, hab.1.2.leL.2⟩
  have leR : cR.2 ≤ (h', b.2.2) := ⟨hab.1.2.leR.1.trans (hab.1.2.hash ▸ hle), hab.1.2.leR.2⟩
  have fresh : ∀ {c : World hs C} {w : (StreamInput C →ₒ Bit).QueryCache},
      FreshFrom R (R.label pre) c →
      (∀ x, (w x).isSome → (c.2 x).isSome ∨ x.2.1 = R.label pre) →
      FreshFrom R (R.label (pre ++ [.and])) (h', w) := by
    intro c w hc hw x hx win
    rw [label]
    rcases hw x hx with h | h
    · have := hc x h win
      omega
    · omega
  have clearEq : cs.failed = false → andClear cs = { cs with
      wires := layerEval (layerGates s.circuits s.layers) cs.wires
      shadow := layerEval (layerGates s.circuits s.layers) cs.shadow
      layer := cs.layer + 1 } := by
    intro hf
    unfold andClear
    rw [ite_eq_right (by simp [hf]), ite_eq_left (by
      rw [R.clear_layer real hset hsym hf, (hcs hf).1]; exact hd),
      R.clear_layer real hset hsym hf, (hcs hf).1]
  have run : ∀ (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
      (ctx : C.Party → Context C) {wires : List (List Bit)} {pending : List Bit},
      (∀ i ∈ R.D.1, st i = none) → (∀ i x, st i = some x → Scheduled s (R.label pre) (ctx i) x) →
      (∀ i, (ctx i).self = i) → Correct R.D st s wires pending →
      Correct R.D (peerNew real K R.D st rs sent)
        { s with stage := .layers, layers := s.layers + 1 }
        (layerEval (layerGates s.circuits s.layers) wires) pending := by
    intro st rs ctx wires pending corrupt sched self h
    have new : ∀ j a', peerNew real K R.D st rs sent j = some a' → ∃ x z, st j = some x ∧
        a' = andState (hiddenHash real R.D) K .peer x z := fun j a' ha' => by
      obtain ⟨_, x, _, hx, _, _, e⟩ := peerNew_some ha'
      exact ⟨x, _, hx, e⟩
    have len : ∀ j x, st j = some x → x.tuples.length = s.tupleCounts.length := fun j x hx => by
      have := congrArg List.length (sched j x hx).2.2.2.2.1
      simpa using this
    refine andNew_correct _ K R.D st _ s new
      (fun j x hx => ⟨(sched j x hx).andGates, len j x hx, (sched j x hx).2.2.1⟩) ?_ h
    exact andNew_clean _ K R.D st _ s.tupleCounts.length new
      (fun j x hx => ⟨by rw [(sched j x hx).1, self], len j x hx⟩)
      (fun i j x y hx hy => by rw [(sched i x hx).andGates, (sched j y hy).andGates]) corrupt
  exact
    { adversary := rfl
      corrupt := fun i hi => ⟨Option.eq_none_iff_forall_ne_some.2 fun a' h =>
          (peerNew_some h).1 hi, Option.eq_none_iff_forall_ne_some.2 fun b' h =>
          (peerNew_some h).1 hi⟩
      live := peer_live real K R rel hab.1 sent
      scheduleL := fun i a' h => by
        obtain ⟨_, x, _, hx, _, _, rfl⟩ := peerNew_some h
        rw [label]
        exact (rel.scheduleL i x hx).and _ K hst hd _ _
      scheduleR := fun i b' h => by
        obtain ⟨_, y, _, hy, _, _, rfl⟩ := peerNew_some h
        rw [label]
        exact (rel.scheduleR i y hy).and _ K hst hd _ _
      registers := fun i a' b' ha' hb' => by
        obtain ⟨_, x, _, hx, _, _, rfl⟩ := peerNew_some ha'
        obtain ⟨_, y, _, hy, _, _, rfl⟩ := peerNew_some hb'
        exact rel.registers i x y hx hy
      hash := rfl
      freshL := fresh rel.freshL hab.1.2.newL
      freshR := fresh rel.freshR hab.1.2.newR
      clear := ⟨full₀, c1.mono leL, c2.mono leR, c3⟩
      known := peer_known real K R rel hab.1 sent
      lackedL := peerNew_lacked real K R.D cL.1.2 a.1 sent R.dealing.seed (R.label pre) a.2.2
        (layerGates s.circuits s.layers)
        (fun k x hx => ⟨by rw [(rel.scheduleL k x hx).1]; rfl, (rel.scheduleL k x hx).andGates⟩)
        (fun k r hr => by obtain ⟨xa, _, _, hxa, _⟩ := and_stOf real R rel hab.1 hr; simp [hxa])
        hab.2.1 rel.lackedL
      lackedR := peerNew_lacked real K R.D cR.1.2 b.1 sent R.emuSeeds (R.label pre) b.2.2
        (layerGates s.circuits s.layers)
        (fun k x hx => ⟨by rw [(rel.scheduleR k x hx).1]; rfl, (rel.scheduleR k x hx).andGates⟩)
        (fun k r hr => by
          have ha : a.1 k ≠ none := fun e => by rw [(hab.1.1 k).2.1.2 e] at hr; cases hr
          obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
          obtain ⟨_, xb, _, _, hxb, _⟩ := and_stOf real R rel hab.1 hr'
          simp [hxb])
        hab.2.2 rel.lackedR
      deviations := peer_deviations real K R rel hab.1 sent
      correct := ⟨andClear cs, by
          rw [Run.clear_append]
          exact (hset.mono leL).bind (by simp only [clearStep_and]; exact Settled.of_pure _ _),
        fun hf => by
          rw [andClear_failed] at hf
          refine ⟨by rw [andClear_circuits]; exact (hcs hf).1, ?_⟩
          rw [clearEq hf]
          exact ⟨run cL.1.2 a.1 _ (fun i hi => (rel.corrupt i hi).1) rel.scheduleL (fun _ => rfl)
              (hcs hf).2.1,
            run cR.1.2 b.1 _ (fun i hi => (rel.corrupt i hi).2) rel.scheduleR (fun _ => rfl)
              (hcs hf).2.2⟩⟩
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := Views.and _ K .peer rel.views hst hd
        (fun i a' h => by
          obtain ⟨_, x, _, hx, _, _, rfl⟩ := peerNew_some h
          exact ⟨x, _, hx, by rw [(rel.scheduleL i x hx).1]; rfl, (rel.scheduleL i x hx).andCount,
            rfl⟩)
        (fun i b' h => by
          obtain ⟨_, y, _, hy, _, _, rfl⟩ := peerNew_some h
          exact ⟨y, _, hy, by rw [(rel.scheduleR i y hy).1]; rfl, (rel.scheduleR i y hy).andCount,
            rfl⟩)
      recordedL := peerNew_recorded real K R.D cL.1.2 a.1 sent (layerGates s.circuits s.layers)
        rel.recordedL
        (fun k x hx => ⟨by rw [(rel.scheduleL k x hx).1]; rfl, (rel.scheduleL k x hx).andGates⟩)
        rel.views.lengthsL agreeL
      recordedR := peerNew_recorded real K R.D cR.1.2 b.1 sent (layerGates s.circuits s.layers)
        rel.recordedR
        (fun k x hx => ⟨by rw [(rel.scheduleR k x hx).1]; rfl, (rel.scheduleR k x hx).andGates⟩)
        rel.views.lengthsR agreeR
      tailsR := rel.tailsR.append fun i b' h => by
        obtain ⟨_, y, _, hy, _, _, rfl⟩ := peerNew_some h
        exact ⟨y, _, hy, rfl, fun T g hg => ⟨andX_past K y T hg, peerZ_past K _ y _ _ T hg⟩⟩ }

/-- The contract of `and` in the peer mode. -/
private theorem andContract_peer [Fintype E] (streams : StreamsSettle hs C real) :
    AndContract real K .peer P :=
  andContract_peer_of real K streams (peerAfter real K)

/-- The contract of `and` in each mode. -/
theorem andContract [Fintype E] (streams : StreamsSettle hs C real) (mode : ReshareMode) :
    AndContract real K mode P := by
  cases mode
  · exact andContract_peer real K streams
  · exact andContract_collector real K streams

end Assemble

end ThresholdLeanXmss.Mpc

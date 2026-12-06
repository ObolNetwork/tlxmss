module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndPhase

/-!
# Messages in collector multiplication

The AND pads give equal messages to the coalition in each exchange. The same honest operators
survive the first exchange in both runs.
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

variable {ι : Type} [indexDecEq : DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

/-! ## The products of equal copies -/

section Products

variable [Field E] [Algebra Bit E] (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem operandShares_congr {T : C.Term} {a b : List (C.Term → List Bit)}
    (h : a.map (· T) = b.map (· T)) (ops : List (ℕ × Affine)) :
    operandShares K a ops T = operandShares K b ops T := by
  funext g
  have cell : ∀ k, (a.getD k fun _ => []) T = (b.getD k fun _ => []) T := by
    intro k
    have e := congrArg (fun l : List (List Bit) => l[k]?) h
    simp only [List.getElem?_map] at e
    cases ha : a[k]? <;> cases hb : b[k]? <;> simp_all [List.getD_eq_getElem?_getD]
  unfold operandShares
  cases ops[g]? with
  | none => rfl
  | some ka => simp only [Affine.share, cell]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The operator's scheduled gates are the gates of the current symbolic layer. -/
theorem Scheduled.andGates {s : Sym} {label : ℕ} {ctx : Context C} {a : ExecState C P}
    (h : Scheduled s label ctx a) : andGates a = layerGates s.circuits s.layers := by
  simp [Mpc.andGates, h.circuits, h.2.2.2.1]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Equal gates and block shares of a term give equal left operand shares. -/
theorem andX_congr {T : C.Term} {a b : ExecState C P} (hg : andGates a = andGates b)
    (h : a.blocks.map (· T) = b.blocks.map (· T)) : andX K a T = andX K b T := by
  unfold andX
  rw [hg]
  exact operandShares_congr K h _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Equal gates and block shares of a term give equal right operand shares. -/
theorem andY_congr {T : C.Term} {a b : ExecState C P} (hg : andGates a = andGates b)
    (h : a.blocks.map (· T) = b.blocks.map (· T)) : andY K a T = andY K b T := by
  unfold andY
  rw [hg]
  exact operandShares_congr K h _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The product share `v_i` reads only the copies of the terms of the pairs of the operator. -/
theorem andV_congr {a b : ExecState C P} (hself : a.ctx.self = b.ctx.self)
    (hg : andGates a = andGates b)
    (h : ∀ T, a.ctx.self ∈ C.holders T → a.blocks.map (· T) = b.blocks.map (· T)) :
    andV K a = andV K b := by
  funext g
  unfold andV mulRep
  rw [hself]
  refine Finset.sum_congr rfl fun AB hAB => ?_
  obtain ⟨h1, h2⟩ := K.pairs_held _ AB hAB
  rw [andX_congr K hg (h AB.1 (hself ▸ h1)), andY_congr K hg (h AB.2 (hself ▸ h2))]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- If the search finds no missing term, the coalition knows every term. -/
theorem known_of_none {D : Coalition C} (h : lackedTerm D.1 = none) (T : C.Term) :
    KnownTo D.1 T := by
  have := List.find?_eq_none.1 h T (ThresholdLeanXmss.Dkg.mem_terms T)
  simpa using this

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Packing bits in index order recovers each listed bit at its first index. -/
theorem bitAt_map_idxOf (l : List ℕ) (f : ℕ → Bit) {g : ℕ} (hg : g ∈ l) :
    Msg.bitAt (some (.bits (l.map f) : Msg E)) (l.idxOf g) = f g := by
  simp [Msg.bitAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_idxOf hg]

end Products

/-! ## The messages -/

section Messages

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An ordinary first-round AND message contains no abort. -/
theorem andOut1_isAbort (x : ExecState C P) (rz : PrssOutput C Bit) (j : C.Party) :
    Msg.isAbort (andOut1 (E := E) K x rz j) = false := by
  unfold andOut1
  split_ifs <;> rfl

/-- The facts of the states of two related cuts that the messages use. -/
structure AndStates (R : Run C P) (s : Sym) {σ : Type} (cL cR : Cut C P (World hs C) σ)
    (i : C.Party) (xa xb : ExecState C P) : Prop where
  selfL : xa.ctx.self = i
  selfR : xb.ctx.self = i
  countL : andCount xa = (layerGates s.circuits s.layers).length
  countR : andCount xb = (layerGates s.circuits s.layers).length
  gates : andGates xa = andGates xb
  known : ∀ T, KnownTo R.D.1 T → SameAt T xa xb

/-- Related cuts give matching AND input state conditions for each operator live in both runs.
-/
theorem Related.andStates (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) {i : C.Party}
    {xa xb : ExecState C P} (ha : cL.1.2 i = some xa) (hb : cR.1.2 i = some xb) :
    AndStates R s cL cR i xa xb := by
  have sa := rel.scheduleL i xa ha
  have sb := rel.scheduleR i xb hb
  exact ⟨by rw [sa.1]; rfl, by rw [sb.1]; rfl, sa.andCount, sb.andCount,
    by rw [sa.andGates, sb.andGates], rel.known i xa xb ha hb⟩

/-- With the pads of `and`, the value `u_i` of an honest operator at a gate whose filled term the
coalition holds is the same in the two runs. -/
theorem AndStates.andU
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E) (R : Run C P) {s : Sym} {σ : Type} {cL cR : Cut C P (World hs C) σ}
    {i : C.Party} {xa xb : ExecState C P} (st : AndStates R s cL cR i xa xb) (hi : i ∉ R.D.1)
    (ha : cL.1.2 i = some xa) (hb : cR.1.2 i = some xb) {rzL rzR : PrssOutput C Bit}
    (rel : DrawRel R.D (andPad K R.D cL.1.2 cR.1.2) (layerGates s.circuits s.layers).length i
      rzL rzR)
    {g : ℕ} (hg : g < (layerGates s.circuits s.layers).length)
    (hk : KnownTo R.D.1 (K.collector g).1) :
    Mpc.andU K xa rzL g = Mpc.andU K xb rzR g :=
  andU_add K R.D cL.1.2 cR.1.2 i hi xa xb ha hb st.selfL st.selfR _ rzL rzR rel g hg
    (fun e => lackedTerm_not_known e hk)
    (fun hl => congrFun (andV_congr K (st.selfL.trans st.selfR.symm) st.gates
      fun T _ => (st.known T (known_of_none hl T)).1) g)

/-- With the pads of `and`, the messages of the first round to the coalition are equal. -/
theorem and_messages1 (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (hab : DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b) :
    firstMessages R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 =
      firstMessages R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1 := by
  funext c' i
  unfold firstMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left h, ite_eq_left h]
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
            have st := rel.andStates real R ha hb
            show (cutTwo _ _ cL.1.2).2 i rzL c' = (cutTwo _ _ cR.1.2).2 i rzR c'
            simp only [cutTwo, ha, hb]
            unfold andOut1
            rw [st.selfL, st.selfR, st.countL, st.countR]
            have ne : c' ≠ i := fun e => h.2 (e ▸ h.1)
            simp only [ne, ne_eq, not_false_eq_true, ite_true]
            congr 2
            refine List.map_congr_left fun g hg => ?_
            obtain ⟨hg1, hg2⟩ := List.mem_filter.1 hg
            have hk : KnownTo R.D.1 (K.collector g).1 :=
              ⟨c', h.1, (of_decide_eq_true hg2) ▸ K.collector_held g⟩
            exact st.andU K R h.2 ha hb (hrel rzL rzR hL hR) (List.mem_range.1 hg1) hk
  · simp only [h, ite_false]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The abort frames of the first round are the same in the two runs. -/
theorem firstMids_isSome (D : Coalition C)
    (loc : ExecState C P → OracleComp (unifSpec + StreamWorld hs C) (PrssOutput C Bit))
    (stL stR : C.Party → Option (ExecState C P))
    (rsL rsR : C.Party → Option (PrssOutput C Bit))
    (hrs : ∀ k, rsL k = none ↔ rsR k = none)
    (hL : ∀ k r, rsL k = some r → (stL k).isSome) (hR : ∀ k r, rsR k = some r → (stR k).isSome)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    (firstMids D loc (andOut1 K) stL rsL sent j).isSome =
      (firstMids D loc (andOut1 K) stR rsR sent j).isSome := by
  have abortOf : ∀ (st : C.Party → Option (ExecState C P))
      (rs : C.Party → Option (PrssOutput C Bit)), (∀ k r, rs k = some r → (st k).isSome) →
      ∀ k, k ∉ D.1 → Msg.isAbort (roundInbox D sent (fun k =>
        firstStep (hs := StreamWorld hs C) (α := ExecState C P) ((cutTwo loc (andOut1 K) st).2 k)
          (rs k)) j k) = (rs k).isNone := by
    intro st rs hst k hk
    simp only [roundInbox, hk, ite_false]
    cases hr : rs k with
    | none => rfl
    | some r =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hst k r hr)
      show Msg.isAbort ((cutTwo loc (andOut1 K) st).2 k r j) = false
      simp only [cutTwo, hx]
      exact andOut1_isAbort K x r j
  have test : (C.parties.any fun k => Msg.isAbort (roundInbox D sent (fun k =>
        firstStep (hs := StreamWorld hs C) (α := ExecState C P)
          ((cutTwo loc (andOut1 K) stL).2 k) (rsL k)) j k)) =
      (C.parties.any fun k => Msg.isAbort (roundInbox D sent (fun k =>
        firstStep (hs := StreamWorld hs C) (α := ExecState C P)
          ((cutTwo loc (andOut1 K) stR).2 k) (rsR k)) j k)) := by
    congr 1
    funext k
    by_cases hk : k ∈ D.1
    · simp [roundInbox, hk]
    · rw [abortOf stL rsL hL k hk, abortOf stR rsR hR k hk]
      cases h1 : rsL k with
      | none => rw [(hrs k).1 h1]
      | some r =>
        cases h2 : rsR k with
        | none => rw [(hrs k).2 h2] at h1; cases h1
        | some r' => rfl
  unfold firstMids midOf
  cases h1 : rsL j with
  | none => rw [(hrs j).1 h1]
  | some r =>
    cases h2 : rsR j with
    | none => rw [(hrs j).2 h2] at h1; cases h1
    | some r' =>
      simp only
      rw [test]
      split_ifs <;> rfl

/-- With the pads of `and`, the messages of the second round to the coalition are equal. -/
theorem and_messages2 (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (hab : DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent : C.Party → C.Party → Option (Msg E)) :
    roundMessages R.D (secondLoc (andLoc (E := E) real R.D)) (andOut2 K)
        (fun s r inbox => pure (andPost real K R.D s r inbox)) cL.1.2
        (firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 sent) =
      roundMessages R.D (secondLoc (andLoc (E := E) real R.D)) (andOut2 K)
        (fun s r inbox => pure (andPost real K R.D s r inbox)) cR.1.2
        (firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1 sent) := by
  have stOf : ∀ k r, a.1 k = some r → ∃ xa xb rzR, cL.1.2 k = some xa ∧ cR.1.2 k = some xb ∧
      b.1 k = some rzR ∧ k ∉ R.D.1 := by
    intro k r hr
    obtain ⟨hnoneL, hnoneR, _⟩ := hab.1 k
    have alive : ¬ (k ∈ R.D.1 ∨ cL.1.2 k = none) := fun no => by
      rw [hnoneL.2 no] at hr
      cases hr
    obtain ⟨xa, hxa⟩ := Option.ne_none_iff_exists'.1 fun e => alive (Or.inr e)
    have hl := rel.live k
    rw [hxa] at hl
    obtain ⟨xb, hxb⟩ := Option.isSome_iff_exists.1 hl.symm
    obtain ⟨rzR, hrR⟩ := Option.ne_none_iff_exists'.1 fun e => by
      rw [hnoneR.1 e] at hr
      cases hr
    exact ⟨xa, xb, rzR, hxa, hxb, hrR, fun m => alive (Or.inl m)⟩
  funext c' i
  unfold roundMessages
  by_cases h : c' ∈ R.D.1 ∧ i ∉ R.D.1
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨hnoneL, hnoneR, hrel⟩ := hab.1 i
    have same := firstMids_isSome K R.D (andLoc (E := E) real R.D) cL.1.2 cR.1.2 a.1 b.1
      (fun k => ⟨fun e => (hab.1 k).2.1.2 e, fun e => (hab.1 k).2.1.1 e⟩)
      (fun k r hr => by obtain ⟨xa, _, _, hxa, _⟩ := stOf k r hr; simp [hxa])
      (fun k r hr => by
        have ha : a.1 k ≠ none := fun e => by rw [(hab.1 k).2.1.2 e] at hr; cases hr
        obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
        obtain ⟨_, xb, _, _, hxb, _⟩ := stOf k r' hr'
        simp [hxb]) sent i
    cases hmL : firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cL.1.2 a.1 sent i with
    | none =>
      rw [hmL] at same
      cases hmR : firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1 sent i with
      | none => rfl
      | some m => rw [hmR] at same; cases same
    | some mL =>
      rw [hmL] at same
      cases hmR : firstMids R.D (andLoc (E := E) real R.D) (andOut1 K) cR.1.2 b.1 sent i with
      | none => rw [hmR] at same; cases same
      | some mR =>
        unfold firstMids midOf at hmL hmR
        cases hL : a.1 i with
        | none => rw [hL] at hmL; cases hmL
        | some rzL =>
          obtain ⟨xa, xb, rzR, ha, hb, hR, _⟩ := stOf i rzL hL
          rw [hL] at hmL
          rw [hR] at hmR
          simp only [h.2, ite_false] at hmL hmR
          split_ifs at hmL hmR
          obtain rfl := Option.some.inj hmL
          obtain rfl := Option.some.inj hmR
          have st := rel.andStates real R ha hb
          show (cutRound _ _ _ cL.1.2).2.1 i _ c' = (cutRound _ _ _ cR.1.2).2.1 i _ c'
          rw [cutRound_out _ _ _ ha, cutRound_out _ _ _ hb]
          unfold andOut2
          rw [st.selfL, st.selfR, st.countL, st.countR]
          have ne : c' ≠ i := fun e => h.2 (e ▸ h.1)
          simp only [ne, ne_eq, not_false_eq_true, ite_true]
          congr 2
          refine List.map_congr_left fun g hg => ?_
          obtain ⟨hg1, hg2⟩ := List.mem_filter.1 hg
          obtain ⟨hg3, hg4⟩ := List.mem_filter.1 hg1
          have hgc : g < (layerGates s.circuits s.layers).length := List.mem_range.1 hg3
          have hk : KnownTo R.D.1 (K.collector g).1 := ⟨c', h.1, of_decide_eq_true hg2⟩
          unfold andSum
          rw [st.selfL, st.selfR, st.countL, st.countR,
            st.andU K R h.2 ha hb (hrel rzL rzR hL hR) hgc hk]
          congr 1
          refine Finset.sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          by_cases hjD : j ∈ R.D.1
          · simp [roundInbox, hjD]
          · simp only [roundInbox, hjD, ite_false]
            cases hjL : a.1 j with
            | none =>
              rw [(hab.1 j).2.1.2 hjL]
              rfl
            | some rj =>
              obtain ⟨xj, yj, rj', hxj, hyj, hjR, _⟩ := stOf j rj hjL
              rw [hjR]
              have stj := rel.andStates real R hxj hyj
              show Msg.bitAt ((cutTwo _ _ cL.1.2).2 j rj i) _ =
                Msg.bitAt ((cutTwo _ _ cR.1.2).2 j rj' i) _
              simp only [cutTwo, hxj, hyj]
              unfold andOut1
              rw [stj.selfL, stj.selfR, stj.countL, stj.countR]
              simp only [hji.symm, ne_eq, not_false_eq_true, ite_true]
              rw [bitAt_map_idxOf _ _ hg1, bitAt_map_idxOf _ _ hg1]
              exact stj.andU K R hjD hxj hyj ((hab.1 j).2.2 rj rj' hjL hjR) hgc hk
  · simp only [h, ite_false]

end Messages

end ThresholdLeanXmss.Mpc

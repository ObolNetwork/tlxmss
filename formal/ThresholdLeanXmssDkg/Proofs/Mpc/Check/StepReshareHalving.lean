module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.StepReshareSlice

/-!
# The reshare of a halving step from the coupling of its draws

The reshare of halving step `j` transports `HalvingInv j` to `HalvingMid j` when the draws of the
two runs keep `ReshareMid` (`HalvingReshareDraws`), as for the slice steps.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal Finset

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E] (K : Constants C E)

/-- The values of the reshare of halving step `j` at an entry. -/
abbrev halvingVal (N j : ℕ) (e : HeadEntry C P E) : ℕ → E :=
  productValues K e.1.ctx (halvingProducts N j e.2.1)

/-- The last local step of the reshare of halving step `j`, with the new sharing and the run
state. -/
private def halvingReshareRest (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (N j : ℕ)
    (e : HeadEntry C P E) (rz : PrssOutput C E) (inbox : Mail C E) :
    Option (HeadEntry C P E × Shares C E) :=
  some ((e.1, e.2.1, reshareRun hash K e.1.ctx 2
      (reshareZ hash K e.1.ctx (halvingVal K N j e) 2 rz inbox) e.2.2),
    reshareZ hash K e.1.ctx (halvingVal K N j e) 2 rz inbox)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The reshare of halving step `j` is a reshare round. -/
private theorem halvingReshareAt_oneRound (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (N j : ℕ) (e : HeadEntry C P E) :
    halvingReshareAt hash K N j e =
      oneRound (checkDraws hash K e.1.ctx 0 2 e.2.2.label)
        (reshareOut hash K e.1.ctx (halvingVal K N j e) 2)
        (fun rz inbox => pure (halvingReshareRest K hash N j e rz inbox)) := by
  unfold halvingReshareAt
  rw [extendMult_run, map_oneRound]
  congr 1

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The soundness of a halving step reads the entries only through the state and the vectors and
the claim. -/
private theorem halvingSound_congr (R : Run C P) (N j : ℕ) {σ : Type} (c₀ : Cut C P (World hs C) σ)
    (x x' : HeadCut C P E (World hs C) σ)
    (hF : (∀ i, i ∉ R.D.1 → (x.1.2 i).isSome) → ∀ {β : Type}
      (F : ExecState C P × ((ℕ → E) × (ℕ → E) × E) → β) (i : C.Party),
      (x.1.2 i).map (fun e => F (e.1, e.2.1)) = (x'.1.2 i).map (fun e => F (e.1, e.2.1)))
    (h : HalvingSound K R N j c₀ x') : HalvingSound K R N j c₀ x := by
  intro all alive nosplit dev
  have hF' := @hF all
  have all' : ∀ i, i ∉ R.D.1 → (x'.1.2 i).isSome := fun i hi => by
    have := hF' (fun _ => ()) i
    have hs := all i hi
    cases h1 : x.1.2 i with
    | none => rw [h1] at hs; cases hs
    | some e =>
      rw [h1] at this
      cases h2 : x'.1.2 i with
      | none => rw [h2] at this; cases this
      | some e' => rfl
  have h1 : ∀ i, (x.1.2 i).map (fun e => e.2.1.2.2) = (x'.1.2 i).map (fun e => e.2.1.2.2) :=
    fun i => hF' (fun p => p.2.2.2) i
  have h2 : ∀ k i, (x.1.2 i).map (fun e => e.2.1.1 k) = (x'.1.2 i).map (fun e => e.2.1.1 k) :=
    fun k i => hF' (fun p => p.2.1 k) i
  have h3 : ∀ k i, (x.1.2 i).map (fun e => e.2.1.2.1 k) = (x'.1.2 i).map (fun e => e.2.1.2.1 k) :=
    fun k i => hF' (fun p => p.2.2.1 k) i
  simp only [h1, h2, h3]
  exact h all' alive nosplit dev

variable (real : Hash C (OracleComp (unifSpec + hs))) [Fintype E]

/-- The draws of the reshare of each halving step keep `ReshareMid` and a shift of the hidden
draws with no error. -/
def HalvingReshareDraws (P : Type) : Prop :=
  ∀ R : Run C P, R.Proper → ∀ (s : Sym) (pre : Program P),
    pre ++ [.check] <+: R.program → pre.symFrom Sym.start = some s →
    s.stage = .rerandomized → ∀ net₀ : NetAdversary hs C E,
      ∀ j < halvings s.tupleBits - sliceBits, ∀ xL xR : HeadCut C P E (World hs C) net₀.State,
        HalvingInv real K R pre s s.tupleBits j xL xR →
        Transports 0 (fun x y => ReshareMid K R xL.1.2 xR.1.2 (fun e => e.1.ctx)
            (halvingVal K s.tupleBits j) 2 (R.label pre + 1 + 2 * (sliceBits + j)) xL.2 xR.2 x y ∧
            ∃ δ, ReshareShift R δ 2 x y)
          ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
            (xL.1.2 i).map (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2))) :
              StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xL.2)
          ((OverPermutation.sequenceFin (roundLocal worldRoles R.D (fun i =>
            (xR.1.2 i).map (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2))) :
              StateT (World hs C) ProbComp (C.Party → Option (PrssOutput C E))).run xR.2)

section ErrEq

variable (R : Run C P)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- The new entry of the reshare of halving step `j` keeps the context and holds the new sharing. -/
private theorem halvingReshareRest_out (N j : ℕ) (e : HeadEntry C P E) (rz : PrssOutput C E)
    (inbox : Mail C E) (z : HeadEntry C P E × Shares C E)
    (h : halvingReshareRest K (hiddenHash real R.D) N j e rz inbox = some z) :
    z.1.1.ctx = e.1.ctx ∧
      z.2 = reshareZ (hiddenHash real R.D) K e.1.ctx (halvingVal K N j e) 2 rz inbox := by
  obtain rfl := (Option.some.inj h).symm
  exact ⟨rfl, rfl⟩

omit [Fintype E] in
/-- The `Conv` share depends only on the held terms. -/
private theorem conv_held_congr (ctx : Context C) (X X' : Shares C E) (k : ℕ)
    (h : ∀ T, ctx.self ∈ C.holders T → X T k = X' T k) : conv K ctx X k = conv K ctx X' k := by
  unfold conv
  exact Finset.sum_congr rfl fun T hT => by rw [h T (Finset.mem_filter.1 hT).2]

omit [Algebra Bit E] [Fintype E] in
/-- One common sharing for per-operator sharings that agree at the honest holders of each term. -/
theorem common_of_agree (U : C.Party → Shares C E)
    (agree : ∀ i i' T, i ∉ R.D.1 → i' ∉ R.D.1 → i ∈ C.holders T → i' ∈ C.holders T →
      U i T = U i' T) :
    ∀ i T, i ∉ R.D.1 → i ∈ C.holders T →
      U i T = if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then U h.choose T else 0 := by
  intro i T hi hT
  have h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T := ⟨i, hi, hT⟩
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact agree i _ T hi h.choose_spec.1 hT h.choose_spec.2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Fintype E] in
/-- **The reshare error of a halving step.** The outputs of the reshare of halving step `j` keep
`ReshareErrEq` with `halvingProd` of the values of the honest shares of the vectors before the
round, when the vectors are `Conv` of sharings with one value at the honest holders of each term,
equal at the known terms in the two runs. This is the premise `resh` of `halvingErrOf_next_eq`. -/
private theorem halvingReshareErrEq_of_round [CharP E 2] (N j : ℕ) {α σ : Type}
    (stL stR : C.Party → Option (HeadEntry C P E)) (lbl : HeadEntry C P E → ℕ) (ρ : ℕ)
    (g : HeadEntry C P E → PrssOutput C E → Mail C E → Option α) (cL cR : World hs C)
    (selfL : ∀ i a, stL i = some a → a.1.ctx.self = i)
    (selfR : ∀ i b, stR i = some b → b.1.ctx.self = i)
    (live : ∀ i, (stL i).isSome = (stR i).isSome)
    (x y : (C.Party → Option (PrssOutput C E)) × World hs C)
    (mid : ReshareMid K R stL stR (fun e => e.1.ctx) (halvingVal K N j) 2 ρ cL cR x y)
    (δ : KeyName C → ℕ → E) (hδ : ∀ n, ¬ Hidden R.D n → δ n = fun _ => 0)
    (shift : ∀ i rL rR, i ∉ R.D.1 → x.1 i = some rL → y.1 i = some rR →
      (∀ T, ∀ k < 2, rL.1 T k = rR.1 T k + if i ∈ C.holders T then δ (.term T) k else 0) ∧
      ∀ j (h : i ≠ j), ∀ k < 2, rL.2 j k = rR.2 j k + δ (.pair (C.pairOf i j h)) k)
    (sent : C.Party → C.Party → Option (Msg E))
    (ctx' : α → Context C) (out : α → Shares C E)
    (hg : ∀ e r inbox z, g e r inbox = some z →
      ctx' z = e.1.ctx ∧ out z = reshareZ (hiddenHash real R.D) K e.1.ctx (halvingVal K N j e) 2 r inbox)
    (liveRound : ∀ i, (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
      (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) g stL x.1 sent i).isSome =
        (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
          (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) g stR y.1 sent i).isSome)
    (cL₀ : Cut C P (World hs C) σ)
    (vec : (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
      (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) g stL x.1 sent i).isSome) →
      NoSplit cL₀.1.2 → ∃ U V U' V' : C.Party → Shares C E,
        (∀ i i' T, i ∉ R.D.1 → i' ∉ R.D.1 → i ∈ C.holders T → i' ∈ C.holders T →
          U i T = U i' T ∧ V i T = V i' T ∧ U' i T = U' i' T ∧ V' i T = V' i' T) ∧
        ∀ i a b, stL i = some a → stR i = some b →
          a.2.1.1 = conv K a.1.ctx (U i) ∧ a.2.1.2.1 = conv K a.1.ctx (V i) ∧
            b.2.1.1 = conv K b.1.ctx (U' i) ∧ b.2.1.2.1 = conv K b.1.ctx (V' i) ∧
              ∀ T, KnownTo R.D.1 T → U i T = U' i T ∧ V i T = V' i T) :
    ReshareErrEq K R ctx' out
      (halvingProd N j (fun k => honestValue K R fun i => (stL i).map fun e => e.2.1.1 k)
        (fun k => honestValue K R fun i => (stL i).map fun e => e.2.1.2.1 k))
      (halvingProd N j (fun k => honestValue K R fun i => (stR i).map fun e => e.2.1.1 k)
        (fun k => honestValue K R fun i => (stR i).map fun e => e.2.1.2.1 k)) cL₀
      (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
        (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) g stL x.1 sent)
      (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) lbl 2)
        (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) g stR y.1 sent) := by
  intro allPost hn k hk
  have base := reshareErrEq_of_round K R real stL stR (fun e => e.1.ctx) lbl (halvingVal K N j) ρ g
    cL cR selfL selfR live x y mid δ hδ shift sent ctx' out hg liveRound cL₀ allPost hn k hk
  have allL : ∀ i, i ∉ R.D.1 → (stL i).isSome := fun i hi => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (allPost i hi)
    obtain ⟨e, -, he, -⟩ := reshareState_some K R real _ _ _ 2 g stL x.1 sent i z hz
    simp [he]
  have allR : ∀ i, i ∉ R.D.1 → (stR i).isSome := fun i hi => by rw [← live i]; exact allL i hi
  obtain ⟨U, V, U', V', agree, convs⟩ := vec allPost hn
  have cU := common_of_agree R U fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').1
  have cV := common_of_agree R V fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').2.1
  have cU' := common_of_agree R U' fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').2.2.1
  have cV' := common_of_agree R V' fun i i' T hi hi' hT hT' => (agree i i' T hi hi' hT hT').2.2.2
  set Uc : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then U h.choose T else 0
  set Vc : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then V h.choose T else 0
  set Uc' : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then U' h.choose T else 0
  set Vc' : Shares C E := fun T => if h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T then V' h.choose T else 0
  have pairAt : ∀ i, i ∉ R.D.1 → ∃ a b, stL i = some a ∧ stR i = some b := fun i hi => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi)
    exact ⟨a, b, ha, hb⟩
  have knownC : ∀ T, KnownTo R.D.1 T → Uc T = Uc' T ∧ Vc T = Vc' T := fun T hT => by
    by_cases h : ∃ l, l ∉ R.D.1 ∧ l ∈ C.holders T
    · obtain ⟨a, b, ha, hb⟩ := pairAt _ h.choose_spec.1
      have e := (convs _ a b ha hb).2.2.2.2 T hT
      simp only [Uc, Vc, Uc', Vc', dite_eq_left_of_eq_true (eq_true h)]
      exact e
    · simp only [Uc, Vc, Uc', Vc', dite_eq_right_of_eq_false (eq_false h), and_self]
  have convL : ∀ i a, i ∉ R.D.1 → stL i = some a →
      a.2.1.1 = conv K a.1.ctx Uc ∧ a.2.1.2.1 = conv K a.1.ctx Vc := fun i a hi ha => by
    obtain ⟨-, b, -, hb⟩ := pairAt i hi
    obtain ⟨e1, e2, -⟩ := convs i a b ha hb
    rw [e1, e2]
    exact ⟨funext fun k => conv_held_congr K _ _ _ k fun T hT => by
        rw [cU i T hi (selfL i a ha ▸ hT)],
      funext fun k => conv_held_congr K _ _ _ k fun T hT => by
        rw [cV i T hi (selfL i a ha ▸ hT)]⟩
  have convR : ∀ i b, i ∉ R.D.1 → stR i = some b →
      b.2.1.1 = conv K b.1.ctx Uc' ∧ b.2.1.2.1 = conv K b.1.ctx Vc' := fun i b hi hb => by
    obtain ⟨a, -, ha, -⟩ := pairAt i hi
    obtain ⟨-, -, e1, e2, -⟩ := convs i a b ha hb
    rw [e1, e2]
    exact ⟨funext fun k => conv_held_congr K _ _ _ k fun T hT => by
        rw [cU' i T hi (selfR i b hb ▸ hT)],
      funext fun k => conv_held_congr K _ _ _ k fun T hT => by
        rw [cV' i T hi (selfR i b hb ▸ hT)]⟩
  let ctxL : C.Party → Context C := fun i => ((stL i).map (·.1.ctx)).getD (localContext i)
  let ctxR : C.Party → Context C := fun i => ((stR i).map (·.1.ctx)).getD (localContext i)
  have sL : ∀ i, (ctxL i).self = i := fun i => by
    cases ha : stL i with
    | none => simp [ctxL, ha, localContext]
    | some a => simp only [ctxL, ha, Option.map_some, Option.getD_some]; exact selfL i a ha
  have sR : ∀ i, (ctxR i).self = i := fun i => by
    cases hb : stR i with
    | none => simp [ctxR, hb, localContext]
    | some b => simp only [ctxR, hb, Option.map_some, Option.getD_some]; exact selfR i b hb
  let cv : C.Party → E := fun i => ((stL i).map (·.2.1.2.2)).getD 0
  let cv' : C.Party → E := fun i => ((stR i).map (·.2.1.2.2)).getD 0
  have prods := honest_halvingProducts_sub K R N j ctxL ctxR sL sR Uc Vc Uc' Vc' cv cv' knownC k hk
  have sumL : ∑ i ∈ univ.filter (· ∉ R.D.1), ((stL i).map (halvingVal K N j · k)).getD 0 =
      ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxL i)
        (halvingProducts N j (conv K (ctxL i) Uc, conv K (ctxL i) Vc, cv i)) k :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (allL i hi')
      obtain ⟨e1, e2⟩ := convL i a hi' ha
      simp only [ctxL, cv, ha, Option.map_some, Option.getD_some, halvingVal, ← e1, ← e2]
  have sumR : ∑ i ∈ univ.filter (· ∉ R.D.1), ((stR i).map (halvingVal K N j · k)).getD 0 =
      ∑ i ∈ univ.filter (· ∉ R.D.1), productValues K (ctxR i)
        (halvingProducts N j (conv K (ctxR i) Uc', conv K (ctxR i) Vc', cv' i)) k :=
    Finset.sum_congr rfl fun i hi => by
      have hi' := (Finset.mem_filter.1 hi).2
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allR i hi')
      obtain ⟨e1, e2⟩ := convR i b hi' hb
      simp only [ctxR, cv', hb, Option.map_some, Option.getD_some, halvingVal, ← e1, ← e2]
  have value : ∀ (st : C.Party → Option (HeadEntry C P E)) (self : ∀ i a, st i = some a →
      a.1.ctx.self = i) (all : ∀ i, i ∉ R.D.1 → (st i).isSome) (f : HeadEntry C P E → ℕ → E)
      (X : Shares C E) (hf : ∀ i a, i ∉ R.D.1 → st i = some a → f a = conv K a.1.ctx X) (k : ℕ),
      (honestValue K R fun i => (st i).map fun e => f e k) = ∑ T, X T k := by
    intro st self all f X hf k
    have e : (honestValue K R fun i => (st i).map fun e => f e k) =
        honestValue K R fun i => (st i).map fun e => conv K e.1.ctx X k := by
      unfold honestValue
      exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (all i hi)
        simp only [ha, Option.map_some, Option.getD_some, hf i a hi ha]) 0
    rw [e]
    exact honestValue_conv_eq K R st (fun e => e.1.ctx) self all (fun _ => X) X
      (fun _ _ _ _ _ _ => rfl) k
  rw [funext (value stL selfL allL (fun e => e.2.1.1) Uc fun i a hi ha => (convL i a hi ha).1),
    funext (value stL selfL allL (fun e => e.2.1.2.1) Vc fun i a hi ha => (convL i a hi ha).2),
    funext (value stR selfR allR (fun e => e.2.1.1) Uc' fun i a hi ha => (convR i a hi ha).1),
    funext (value stR selfR allR (fun e => e.2.1.2.1) Vc' fun i a hi ha => (convR i a hi ha).2)]
  beta_reduce at base
  rw [sumL, sumR] at base
  linear_combination base + prods

end ErrEq

omit [Fintype E] in
/-- `HalvingReshareStep` from the coupling of the draws. -/
theorem halvingReshareStep_of_draws (draws : HalvingReshareDraws K real P) :
    HalvingReshareStep real K P := by
  intro R proper s pre path hsym hst net₀ j hj xL xR inv
  have hdraws := draws R proper s pre path hsym hst net₀ j hj xL xR inv
  obtain ⟨cL₀, cR₀, frame, convs, claimPre, soundR, errEq⟩ := inv
  set N := s.tupleBits
  set ρ := R.label pre + 1 + 2 * (sliceBits + j) with hρ
  set H := hiddenHash real R.D
  have selfL : ∀ i a, xL.1.2 i = some a → (a.1.ctx).self = i := fun i a ha => by
    rw [(frame.before.scheduleL i a.1 (frame.stateL i a ha)).1]
    rfl
  have selfR : ∀ i b, xR.1.2 i = some b → (b.1.ctx).self = i := fun i b hb => by
    rw [(frame.before.scheduleR i b.1 (frame.stateR i b hb)).1]
    rfl
  have bnd : s.tupleCounts.sum + elementBits * (2 * (sliceBits + j)) + 2 * elementBits ≤
      s.tupleCounts.sum + elementBits * (2 * (sliceBits + j) + 2) := le_of_eq (by ring)
  refine reshareRound_of_mid K R real net₀ xL xR (fun e => e.1.ctx) (fun e => e.2.2.label)
    (halvingVal K N j) ρ 2 (halvingReshareRest K H N j) (halvingReshareAt H K N j)
    (fun e => halvingReshareAt_oneRound K H N j e) frame.adversary frame.live selfL selfR _ (fun _ _ h => h.1) hdraws 0
    _ (fun _ => False)
    (le_of_eq ((prEvent_eq_zero_iff _ _).2 fun _ _ h => h)) ?_ ?_
  · intro x y m _ _
    obtain ⟨m, -⟩ := m
    refine ⟨cL₀, cR₀, reshareFrame_next K R real _ _ 2 frame _ _ (·.2) rfl bnd rfl (fun _ => rfl)
        m.2.2.2.2.1 m.2.2.2.2.2.1 m.2.2.2.2.2.2.1
        (freshFrom_succ R ρ xL.2 x.2 frame.freshL m.2.2.2.2.2.2.2.1)
        (freshFrom_succ R ρ xR.2 y.2 frame.freshR m.2.2.2.2.2.2.2.2)
        (fun i e h => by simp at h) (fun i e h => by simp at h)
        (fun i a b h => by simp at h) (fun i i' a b h => by simp at h)
        (fun i i' a b h => by simp at h),
      ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
        fun i a b h => by simp at h⟩,
      ⟨fun _ => 0, fun _ => 0, fun _ _ _ _ _ _ _ => ⟨rfl, rfl⟩, fun i a b h => by simp at h⟩,
      ⟨fun i a b h => by simp at h, fun i i' a b h => by simp at h, fun i i' a b h => by simp at h⟩,
      halvingSound_none K R N j cR₀ xL.1.1 y.2,
      fun _ _ => ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0,
        fun _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun i a b h => by simp [fstCut] at h⟩, rfl⟩,
      fun _ _ _ _ => rfl⟩
  · intro x y m state' sent h' hle' _
    obtain ⟨m, δ, hδ, shiftD⟩ := m
    have grows : ∀ (c w : World hs C), c ≤ w → w.1 ≤ h' → c ≤ (h', w.2) := fun c w hcw hw =>
      Prod.le_def.2 ⟨(Prod.le_def.1 hcw).1.trans hw, (Prod.le_def.1 hcw).2⟩
    have shape : ∀ (st : C.Party → Option (HeadEntry C P E))
        (rs : C.Party → Option (PrssOutput C E)) (i : C.Party) (e' : HeadEntry C P E × Shares C E),
        roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) (halvingReshareRest K H N j)
          st rs sent i = some e' →
        ∃ e r, st i = some e ∧ rs i = some r ∧ i ∉ R.D.1 ∧
          (∀ k, Msg.isAbort (reshareInbox K R real (fun e => e.1.ctx) (fun e => e.2.2.label)
            (halvingVal K N j) 2 (halvingReshareRest K H N j) st rs sent i k) = false) ∧
          e'.1 = (e.1, e.2.1, reshareRun H K e.1.ctx 2 e'.2 e.2.2) ∧
          e'.2 = reshareZ H K e.1.ctx (halvingVal K N j e) 2 r
            (reshareInbox K R real (fun e => e.1.ctx) (fun e => e.2.2.label)
              (halvingVal K N j) 2 (halvingReshareRest K H N j) st rs sent i) := by
      intro st rs i e' h
      obtain ⟨e, r, he, hr, hi, ab, hp⟩ := reshareState_some K R real _ _ _ 2 _ st rs sent i e' h
      obtain rfl := (Option.some.inj hp).symm
      exact ⟨e, r, he, hr, hi, ab, rfl, rfl⟩
    have hrsL : ∀ k r, x.1 k = some r → ∃ a, xL.1.2 k = some a := fun k r hr => by
      cases ha : xL.1.2 k with
      | none => rw [(m.1 k).1.2 (Or.inr ha)] at hr; cases hr
      | some a => exact ⟨a, rfl⟩
    have hrsR : ∀ k r, y.1 k = some r → ∃ b, xR.1.2 k = some b := fun k r hr => by
      have hx : x.1 k ≠ none := fun e => by rw [(m.1 k).2.2 e] at hr; cases hr
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 hx
      obtain ⟨a, ha⟩ := hrsL k r' hr'
      have hl := frame.live k
      rw [ha] at hl
      exact Option.isSome_iff_exists.1 hl.symm
    have outs : ReshareOuts R (·.2)
        (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) (halvingReshareRest K H N j)
          xL.1.2 x.1 sent)
        (roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2)
          (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) (halvingReshareRest K H N j)
          xR.1.2 y.1 sent) := by
      refine ⟨?_, ?_, ?_⟩
      · intro i a b ha hb T hT k hk
        obtain ⟨ea, ra, hea, hra, -, -, -, ha2⟩ := shape _ _ i a ha
        obtain ⟨eb, rb, heb, hrb, -, -, -, hb2⟩ := shape _ _ i b hb
        dsimp only
        rw [ha2, hb2]
        exact reshareZ_known K R real xL.1.2 xR.1.2 _ _ _ 2 ρ _ xL.2 xR.2 selfL selfR frame.live
          x y m sent i ea eb ra rb hea heb hra hrb T hT k hk
      · intro i i' a b ha hb T hT hi hi' k hk
        obtain ⟨ea, ra, hea, hra, hiD, ab, -, ha2⟩ := shape _ _ i a ha
        obtain ⟨eb, rb, heb, hrb, hiD', ab', -, hb2⟩ := shape _ _ i' b hb
        dsimp only
        rw [ha2, hb2]
        exact reshareZ_lacked K R real xL.1.2 _ _ _ 2 _ selfL x.1 hrsL m.2.2.1 sent i i' ea eb ra rb
          hea heb hra hrb hiD hiD' ab ab' T hT hi hi' k hk
      · intro i i' a b ha hb T hT hi hi' k hk
        obtain ⟨ea, ra, hea, hra, hiD, ab, -, ha2⟩ := shape _ _ i a ha
        obtain ⟨eb, rb, heb, hrb, hiD', ab', -, hb2⟩ := shape _ _ i' b hb
        dsimp only
        rw [ha2, hb2]
        exact reshareZ_lacked K R real xR.1.2 _ _ _ 2 _ selfR y.1 hrsR m.2.2.2.1 sent i i' ea eb ra rb
          hea heb hra hrb hiD hiD' ab ab' T hT hi hi' k hk
    refine ⟨cL₀, cR₀, reshareFrame_next K R real _ _ 2 frame _ _ (·.2) rfl bnd rfl
        (reshareState_live K R real xL.1.2 xR.1.2 _ _ _ 2 ρ _ xL.2 xR.2 frame.live x y m sent
          (fun _ _ _ => rfl))
        rfl (grows xL.2 x.2 m.2.2.2.2.2.1 hle')
        (grows xR.2 y.2 m.2.2.2.2.2.2.1 (m.2.2.2.2.1 ▸ hle'))
        (freshFrom_succ R ρ xL.2 (h', x.2.2) frame.freshL m.2.2.2.2.2.2.2.1)
        (freshFrom_succ R ρ xR.2 (h', y.2.2) frame.freshR m.2.2.2.2.2.2.2.2)
        (fun i e' h => by
          obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape _ _ i e' h
          exact ⟨e, he, by rw [h1], by rw [h1]⟩)
        (fun i e' h => by
          obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape _ _ i e' h
          exact ⟨e, he, by rw [h1], by rw [h1]⟩) (fun i a b ha hb T hT _ => outs.1 i a b ha hb T hT)
        outs.2.1 outs.2.2, ?_, ?_, outs, ?_, ?_, ?_⟩
    · obtain ⟨U, V, U', V', agree, convs'⟩ := convs
      refine ⟨U, V, U', V', fun all => agree fun k hk => ?_, fun i a b ha hb => ?_⟩
      · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
        obtain ⟨e, -, he, -⟩ := shape _ _ k e' he'
        simp [he]
      · obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
        obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i b hb
        rw [ha1, hb1]
        exact convs' i ea eb hea heb
    · obtain ⟨W, W', agreeW, preW⟩ := claimPre
      refine ⟨W, W', fun all => agreeW fun k hk => ?_, fun i a b ha hb => ?_⟩
      · obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 (all k hk)
        obtain ⟨e, -, he, -⟩ := shape _ _ k e' he'
        simp [he]
      · obtain ⟨ea, -, hea, -, -, -, ha1, -⟩ := shape _ _ i a ha
        obtain ⟨eb, -, heb, -, -, -, hb1, -⟩ := shape _ _ i b hb
        dsimp only
        rw [ha1, hb1]
        exact preW i ea eb hea heb
    · set stR' := roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2)
        (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) (halvingReshareRest K H N j)
        xR.1.2 y.1 sent with hstR'
      have back : ∀ i b, stR' i = some b → ∃ e, xR.1.2 i = some e ∧ i ∉ R.D.1 ∧
          b.1 = (e.1, e.2.1, b.1.2.2) := fun i b hb => by
        obtain ⟨e, -, he, -, hi, -, h1, -⟩ := shape _ _ i b hb
        exact ⟨e, he, hi, by rw [h1]⟩
      refine halvingSound_congr K R N j cR₀ _ xR (fun all β F i => ?_) soundR
      by_cases hi : i ∈ R.D.1
      · rw [frame.corruptR real R pre s (liftNet net₀) i hi]
        cases hb : stR' i with
        | none => simp [fstCut, hb]
        | some b =>
          obtain ⟨_, _, hiD, _⟩ := back i b hb
          exact absurd hi hiD
      · cases hb : stR' i with
        | none =>
          have := all i hi
          simp [fstCut, hb] at this
        | some b =>
          obtain ⟨e, he, -, h1⟩ := back i b hb
          simp only [fstCut, hb, he, Option.map_some]
          rw [h1]
    · have liveRound := reshareState_live K R real xL.1.2 xR.1.2 (fun e => e.1.ctx)
        (fun e => e.2.2.label) (halvingVal K N j) 2 ρ (halvingReshareRest K H N j) xL.2 xR.2
        frame.live x y m sent (fun _ _ _ => rfl)
      have fields : ∀ (st : C.Party → Option (HeadEntry C P E))
          (rs : C.Party → Option (PrssOutput C E)), (∀ i, i ∈ R.D.1 → st i = none) →
          (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
            (fun e => e.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2)
            (halvingReshareRest K H N j) st rs sent i).isSome) →
          ∀ {β : Type} (F : ExecState C P × ((ℕ → E) × (ℕ → E) × E) → β) (i : C.Party),
          ((roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2)
            (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) (halvingReshareRest K H N j)
            st rs sent i).map Prod.fst).map (fun e => F (e.1, e.2.1)) =
            (st i).map (fun e => F (e.1, e.2.1)) := by
        intro st rs cor allP β F i
        by_cases hi : i ∈ R.D.1
        · rw [cor i hi]
          cases hb : roundState R.D (reshareLoc K R real (fun e => e.1.ctx) (fun e => e.2.2.label) 2)
            (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2) (halvingReshareRest K H N j)
            st rs sent i with
          | none => rfl
          | some b =>
            obtain ⟨e, -, -, -, hiD, -⟩ := shape st rs i b hb
            exact absurd hi hiD
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allP i hi)
          obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape st rs i b hb
          rw [hb, he]
          simp only [Option.map_some, h1]
      refine halvingErrEq_congr K R N j cL₀ _ _ xL xR (fun allP β F i => ?_) (fun allP β F i => ?_)
        errEq
      · exact fields xL.1.2 x.1 (frame.corruptL real R pre s (liftNet net₀))
          (fun i hi => by simpa [fstCut] using allP i hi) F i
      · exact fields xR.1.2 y.1 (frame.corruptR real R pre s (liftNet net₀))
          (fun i hi => by rw [← liveRound i]; simpa [fstCut] using allP i hi) F i
    · let : CharP E 2 := ThresholdLeanXmss.Dkg.charTwo
      have liveRound := reshareState_live K R real xL.1.2 xR.1.2 (fun e => e.1.ctx)
        (fun e => e.2.2.label) (halvingVal K N j) 2 ρ (halvingReshareRest K H N j) xL.2 xR.2
        frame.live x y m sent (fun _ _ _ => rfl)
      have preLive : ∀ (st : C.Party → Option (HeadEntry C P E))
          (rs : C.Party → Option (PrssOutput C E)),
          (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
            (fun e => e.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2)
            (halvingReshareRest K H N j) st rs sent i).isSome) → ∀ i, i ∉ R.D.1 → (st i).isSome :=
        fun st rs allP i hi => by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allP i hi)
          obtain ⟨e, -, he, -⟩ := shape st rs i b hb
          simp [he]
      have hv : ∀ (st : C.Party → Option (HeadEntry C P E))
          (rs : C.Party → Option (PrssOutput C E)),
          (∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
            (fun e => e.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2)
            (halvingReshareRest K H N j) st rs sent i).isSome) →
          ∀ f : (ℕ → E) × (ℕ → E) × E → E,
          (honestValue K R fun i => (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
            (fun e => e.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2)
            (halvingReshareRest K H N j) st rs sent i).map fun a => f a.1.2.1) =
            honestValue K R fun i => (st i).map fun e => f e.2.1 := by
        intro st rs allP f
        unfold honestValue
        exact interpolate_congr_honest K R.D.1 _ _ (fun i hi => by
          obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (allP i hi)
          obtain ⟨e, -, he, -, -, -, h1, -⟩ := shape st rs i b hb
          simp only [hb, he, Option.map_some, Option.getD_some, h1]) 0
      refine fun allPost hn k hk => ?_
      have allPostR : ∀ i, i ∉ R.D.1 → (roundState R.D (reshareLoc K R real (fun e => e.1.ctx)
          (fun e => e.2.2.label) 2) (reshareMsg K R real (fun e => e.1.ctx) (halvingVal K N j) 2)
          (halvingReshareRest K H N j) xR.1.2 y.1 sent i).isSome := fun i hi => by
        rw [← liveRound i]; exact allPost i hi
      have base := halvingReshareErrEq_of_round K real R N j xL.1.2 xR.1.2 (fun e => e.2.2.label) ρ
        (halvingReshareRest K H N j) xL.2 xR.2 selfL selfR frame.live x y m δ hδ shiftD sent
        (fun z => z.1.1.ctx) (·.2) (halvingReshareRest_out K real R N j) liveRound cL₀
        (fun allP hn' => (errEq (preLive xL.1.2 x.1 allP) hn').1)
      have b := base allPost hn k hk
      have e1 := funext fun k' => hv xL.1.2 x.1 allPost (fun p => p.1 k')
      have e2 := funext fun k' => hv xL.1.2 x.1 allPost (fun p => p.2.1 k')
      have e3 := funext fun k' => hv xR.1.2 y.1 allPostR (fun p => p.1 k')
      have e4 := funext fun k' => hv xR.1.2 y.1 allPostR (fun p => p.2.1 k')
      beta_reduce at e1 e2 e3 e4
      dsimp only
      rw [e1, e2, e3, e4]
      exact b

end ThresholdLeanXmss.Mpc

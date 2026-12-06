module

public import ThresholdLeanXmssDkg.Proofs.Mpc.After
public import ThresholdLeanXmssDkg.Proofs.Mpc.StreamSettle

/-!
# The contract of `rerand`

The relation after the round of `rerand`, from the relation before it, the coupling of the PRSS
draws with the pads of `rerand`, and the stream values of each run in the cache.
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

/-! ## The labels of a prefix -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A sum of a measure in `ℕ` over a prefix is not more than over the program. -/
theorem sumFrom_le_append (f : Sym → Instr P → ℕ) :
    ∀ (p q : Program P) (s : Sym), Program.sumFrom f s p ≤ Program.sumFrom f s (p ++ q)
  | [], _, _ => Nat.zero_le _
  | i :: p, q, s => by
      show f s i + _ ≤ f s i + _
      cases h : i.next s with
      | none => exact le_rfl
      | some s' => exact Nat.add_le_add_left (sumFrom_le_append f p q s') _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The next round label after a prefix of a proper run is a label of the session. -/
theorem Run.window_of_path (R : Run C P) (proper : R.Proper) {pre : Program P} {s : Sym}
    {i : Instr P} (hsym : pre.symFrom Sym.start = some s) (path : pre ++ [i] <+: R.program) :
    R.window (R.label pre) := by
  obtain ⟨t, ht⟩ := path
  have total := proper.2.2.2
  have le := sumFrom_le_append (fun s i => i.labels s) (pre ++ [i]) t Sym.start
  rw [ht, sumFrom_append_single _ hsym] at le
  have lt : pre.labels Sym.start < labelSpace := by
    unfold Program.labels at total ⊢
    omega
  unfold Run.window Run.label
  rw [add_mul, one_mul]
  omega

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The next round label after `rerand`. -/
theorem Run.label_rerand (R : Run C P) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) :
    R.label (pre ++ [.rerand]) = R.label pre + 1 := by
  simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels, add_assoc]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- `rerand` keeps the clear evaluation. -/
theorem clearStep_rerand (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (cs : ClearState P) :
    Instr.clearStep hash seeds second cs (.rerand : Instr P) = pure cs := by
  unfold Instr.clearStep
  split <;> simp [Instr.clear]

/-! ## The round of `rerand` -/

section Round

variable (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) [Field E] [Algebra Bit E]
  (K : Constants C E) (D : Coalition C)

/-- The inbox of operator `j` in the round of `rerand`. -/
def rerandInbox (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox D sent (fun k => roundStep
    ((cutRound (fun x => rerandDraws (E := E) hash x.ctx x.run.label x.pending.2)
      (rerandOut hash K) (fun s rz inbox => pure (some (rerandState hash K s rz inbox))) st).2.1 k)
    ((cutRound (fun x => rerandDraws (E := E) hash x.ctx x.run.label x.pending.2)
      (rerandOut hash K) (fun s rz inbox => pure (some (rerandState hash K s rz inbox))) st).2.2 k)
    (rs k)) j

/-- The new states after the round of `rerand`. -/
def rerandNew (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent : C.Party → C.Party → Option (Msg E)) : C.Party → Option (ExecState C P) :=
  roundState D (fun x => rerandDraws (E := E) hash x.ctx x.run.label x.pending.2) (rerandOut hash K)
    (fun x rz inbox => some (rerandState hash K x rz inbox)) st rs sent

variable {hash K D}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem rerandInbox_corrupt {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∈ D.1) : rerandInbox hash K D st rs sent j k = sent k j := by
  simp [rerandInbox, roundInbox, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The inbox contains the rerandomization message of each live honest sender with draws. -/
theorem rerandInbox_honest {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} {x : ExecState C P} {rz : PrssOutput C Bit} (hk : k ∉ D.1)
    (hx : st k = some x) (hr : rs k = some rz) :
    rerandInbox hash K D st rs sent j k = rerandOut hash K x rz j := by
  simp [rerandInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem rerandInbox_abort {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∉ D.1) (hr : rs k = none) :
    rerandInbox hash K D st rs sent j k = some .abort := by
  simp [rerandInbox, roundInbox, hk, hr, roundStep, Step.delivered]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The outbox of `rerand` has no abort frame. -/
theorem rerandOut_isAbort (x : ExecState C P) (rz : PrssOutput C Bit) (j : C.Party) :
    Msg.isAbort (rerandOut hash K x rz j) = false := by
  unfold rerandOut
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A new state is the state after `rerand` of an honest operator with a state and draws, with no
abort frame in its inbox. -/
theorem rerandNew_some {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {a' : ExecState C P} (h : rerandNew hash K D st rs sent j = some a') :
    j ∉ D.1 ∧ ∃ x rz, st j = some x ∧ rs j = some rz ∧
      (C.parties.any fun k => Msg.isAbort (rerandInbox hash K D st rs sent j k)) = false ∧
      a' = rerandState hash K x rz (rerandInbox hash K D st rs sent j) := by
  unfold rerandNew roundState at h
  cases hr : rs j with
  | none => simp [hr] at h
  | some rz =>
    cases hx : st j with
    | none => simp [hr, hx] at h
    | some x =>
      simp only [hr, hx] at h
      split_ifs at h with hj ab
      first
        | (cases h; done)
        | exact ⟨hj, x, rz, rfl, rfl, Bool.eq_false_iff.2 ab, (Option.some.inj h).symm⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest operator with no draws sends abort frames, so no operator gets a new state. -/
private theorem rerandNew_full {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {a' : ExecState C P} (h : rerandNew hash K D st rs sent j = some a') :
    ∀ k, k ∉ D.1 → (rs k).isSome := by
  intro k hk
  obtain ⟨_, _, _, _, _, ab, _⟩ := rerandNew_some h
  by_contra hn
  have hnone : rs k = none := Option.not_isSome_iff_eq_none.1 hn
  have : (C.parties.any fun k => Msg.isAbort (rerandInbox hash K D st rs sent j k)) = true :=
    List.any_eq_true.2 ⟨k, by simp [Committee.parties], by rw [rerandInbox_abort hk hnone]; rfl⟩
  rw [this] at ab
  cases ab

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live honest operator with draws applies the state update if its inbox contains no abort.
-/
theorem rerandNew_of {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {x : ExecState C P} {rz : PrssOutput C Bit} (hj : j ∉ D.1) (hx : st j = some x)
    (hr : rs j = some rz)
    (ab : (C.parties.any fun k => Msg.isAbort (rerandInbox hash K D st rs sent j k)) = false) :
    rerandNew hash K D st rs sent j =
      some (rerandState hash K x rz (rerandInbox hash K D st rs sent j)) := by
  unfold rerandNew roundState
  simp only [hr, hx]
  split_ifs
  all_goals first
    | rfl

    | exact absurd ‹_ = true› (Bool.eq_false_iff.1 ab)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The states computed from the rerandomization round satisfy the state transition relation. -/
theorem rerandNew.new {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent : C.Party → C.Party → Option (Msg E)} :
    RerandNew hash K D st (rerandNew hash K D st rs sent) := fun j a' h => by
  obtain ⟨hj, x, rz, hx, _, _, e⟩ := rerandNew_some h
  exact ⟨hj, x, rz, _, hx, e⟩

end Round

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A cut with no state. -/
theorem recordedCopies_none : RecordedCopies (fun _ => none : C.Party → Option (ExecState C P)) :=
  fun _ _ _ _ h => by cases h

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest holders of a term in the real run have views of one length. -/
theorem Views.lengthsL {s : Sym} {stL stR : C.Party → Option (ExecState C P)}
    (h : Views s stL stR) : ∀ i j a b, stL i = some a → stL j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length := by
  obtain ⟨_, _, lenL, _⟩ := h
  intro i j a b ha hb T hi hj
  rw [lenL i a ha T hi, lenL j b hb T hj]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The honest holders of a term in the emulated run have views of one length. -/
theorem Views.lengthsR {s : Sym} {stL stR : C.Party → Option (ExecState C P)}
    (h : Views s stL stR) : ∀ i j a b, stR i = some a → stR j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length := by
  obtain ⟨_, _, _, lenR⟩ := h
  intro i j a b ha hb T hi hj
  rw [lenR i a ha T hi, lenR j b hb T hj]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After the round of `rerand`. A filled term records each new value in its view. A term with no
filler takes the stream of the term, and `draws` says that its holders draw one value. -/
private theorem recordedCopies_rerand [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (D : Coalition C) {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} (sent : C.Party → C.Party → Option (Msg E))
    (h : RecordedCopies st) (count : ℕ)
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ x.pending.2 = count)
    (lengths : ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length)
    (draws : ∀ i j rz rz', rs i = some rz → rs j = some rz' → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → T ∉ filledTerms K → ∀ g < count, rz.1 T g = rz'.1 T g) :
    RecordedCopies (rerandNew hash K D st rs sent) := by
  intro i j a' b' ha' hb' T hi hj hh
  obtain ⟨_, x, rzx, hx, hrx, _, rfl⟩ := rerandNew_some ha'
  obtain ⟨_, x', rzx', hx', hrx', _, rfl⟩ := rerandNew_some hb'
  obtain ⟨si, wi⟩ := self i x hx
  obtain ⟨sj, wj⟩ := self j x' hx'
  change (if x.ctx.self ∈ C.holders T then _ else _) =
    (if x'.ctx.self ∈ C.holders T then _ else _) at hh
  rw [si, sj, ite_eq_left hi, ite_eq_left hj, wi, wj] at hh
  obtain ⟨old, new⟩ := List.append_inj hh (lengths i j x x' hx hx' T hi hj)
  refine sameAt_rerand hash K (h i j x x' hx hx' T hi hj old)
    (by rw [si, sj]; exact ⟨fun _ => hj, fun _ => hi⟩) (by rw [wi, wj]) rzx rzx' _ _ ?_
  funext g
  by_cases hg : count ≤ g
  · unfold rerandZ
    rw [wi, wj]
    simp [hg]
  by_cases hf : T ∈ filledTerms K
  · have fill : ∀ g, (filler K .peer T g).isSome = true := fun g => by
      obtain ⟨k₀, _, hk₀⟩ := Finset.mem_map.1 hf
      exact List.find?_isSome.2 ⟨k₀, by simp [Committee.parties], by simpa using hk₀⟩
    have single : ∀ (f : ℕ → Bit) (l : List ℕ), l.flatMap (fun x => [f x]) = l.map f := by
      intro f l
      induction l with
      | nil => rfl
      | cons a l ih => simp [ih]
    simp only [fill, List.filter_true, bitCodec, Function.comp_def, single] at new
    exact (List.map_inj_left.1 new) g (List.mem_range.2 (Nat.lt_of_not_le hg))
  · have hiT : ¬ (i ∉ C.holders T ∨ count ≤ g) := by simp [hi, hg]
    have hjT : ¬ (j ∉ C.holders T ∨ count ≤ g) := by simp [hj, hg]
    unfold rerandZ
    rw [si, sj, wi, wj, ite_eq_right hiT, ite_eq_right hjT, ite_eq_right hf, ite_eq_right hf]
    exact draws i j rzx rzx' hrx hrx' T hi hj hf g (Nat.lt_of_not_le hg)

/-! ## The relation after the round -/

section Relation

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The facts of the states before `rerand` that the sums after it use. -/
private theorem Related.rerandOld (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR) :
    RerandOld cL.1.2 s.pendingWidth s.tupleCounts.length ∧
      RerandOld cR.1.2 s.pendingWidth s.tupleCounts.length := by
  have of : ∀ {ctx : C.Party → Context C} (st : C.Party → Option (ExecState C P)),
      (∀ i x, st i = some x → Scheduled s (R.label pre) (ctx i) x) → (∀ i, (ctx i).self = i) →
      RerandOld st s.pendingWidth s.tupleCounts.length := by
    intro ctx st h self j x hx
    obtain ⟨h1, _, _, _, h5, h6, _, _, _, h10⟩ := h j x hx
    refine ⟨by rw [h1, self], h6, by rw [← h5, List.length_map], fun T g hg => h10 T g ?_⟩
    rw [h6]
    exact hg
  exact ⟨of cL.1.2 rel.scheduleL fun _ => rfl, of cR.1.2 rel.scheduleR fun _ => rfl⟩

/-- When all honest operators abort, the cuts after rerandomization satisfy the relation for
absent states. -/
private theorem Related.rerandDead (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (hsym : pre.symFrom Sym.start = some s)
    (_hst : s.stage = .selected) (rel : Related real R pre s cL cR) (state : σ)
    (wL wR : World hs C) {pad : KeyName C → ℕ → Bit}
    (inv : DrawInv R.D R.keyL R.keyR (R.label pre) 0 pad cL.2 cR.2 wL wR) :
    Related real R (pre ++ [.rerand]) { s with stage := .rerandomized }
      ((state, fun _ => none), wL) ((state, fun _ => none), wR) := by
  have label := R.label_rerand hsym
  have fresh : ∀ {c w : World hs C}, FreshFrom R (R.label pre) c →
      (∀ x, (w.2 x).isSome → (c.2 x).isSome ∨ x.2.1 = R.label pre) →
      FreshFrom R (R.label (pre ++ [.rerand])) w := by
    intro c w hc hw x hx win
    rw [label]
    rcases hw x hx with h | h
    · have := hc x h win
      omega
    · omega
  have dead : ∀ {wires : List (List Bit)} {pending : List Bit},
      Correct R.D (fun _ => none : C.Party → Option (ExecState C P))
        { s with stage := .rerandomized } wires pending := by
    intro wires pending cl
    obtain ⟨i, hi⟩ := exists_honest R.D
    exact absurd (cl.1 i hi) (by simp)
  obtain ⟨full, h1, h2, h3⟩ := rel.clear
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  exact
    { adversary := rfl
      corrupt := fun _ _ => ⟨rfl, rfl⟩
      live := fun _ => rfl
      scheduleL := fun _ _ h => by cases h
      scheduleR := fun _ _ h => by cases h
      registers := fun _ _ _ h => by cases h
      hash := inv.hash
      freshL := fresh rel.freshL inv.newL
      freshR := fresh rel.freshR inv.newR
      clear := ⟨full, h1.mono inv.leL, h2.mono inv.leR, h3⟩
      known := fun _ _ _ h => by cases h
      lackedL := fun _ _ _ _ h => by cases h
      lackedR := fun _ _ _ _ h => by cases h
      deviations := fun _ _ _ _ => rfl
      correct := ⟨cs, by
          rw [Run.clear_append]
          exact (hset.mono inv.leL).bind (by simp only [clearStep_rerand]; exact Settled.of_pure _ _),
        fun hf => ⟨(hcs hf).1, dead, dead⟩⟩
      rerandomized := fun _ => ⟨fun _ _ => 0, fun _ _ _ h => (by cases h),
        fun _ _ _ h => (by cases h)⟩
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := views_empty _ (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      recordedL := recordedCopies_none
      recordedR := recordedCopies_none
      tailsR := fun _ _ h => by cases h }

/-- The relation after the round of `rerand`, from the relation before it, the draws of the two
runs with the pads of `rerand`, and the stream values of each run in its cache. -/
private theorem Related.rerand (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (hsym : pre.symFrom Sym.start = some s)
    (hst : s.stage = .selected) (rel : Related real R pre s cL cR)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C)
    (hab : DrawsMid R (rerandPad K R.D cL.1.2 cR.1.2) (R.label pre) s.pendingWidth cL cR a b)
    (recL : ∀ i rz, a.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
      ∀ g < s.pendingWidth,
        a.2.2 (cell (.term T) (R.dealing.seed T) (R.label pre) g) = some (rz.1 T g))
    (recR : ∀ i rz, b.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
      ∀ g < s.pendingWidth,
        b.2.2 (cell (.term T) (R.emuSeeds T) (R.label pre) g) = some (rz.1 T g))
    (agreeL : ∀ i j rz rz', a.1 i = some rz → a.1 j = some rz' → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → T ∉ filledTerms K → ∀ g < s.pendingWidth, rz.1 T g = rz'.1 T g)
    (agreeR : ∀ i j rz rz', b.1 i = some rz → b.1 j = some rz' → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → T ∉ filledTerms K → ∀ g < s.pendingWidth, rz.1 T g = rz'.1 T g)
    (state' : σ) (sent : C.Party → C.Party → Option (Msg E)) (h' : hs.QueryCache)
    (hle : a.2.1 ≤ h') :
    Related real R (pre ++ [.rerand]) { s with stage := .rerandomized }
      ((state', rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent), (h', a.2.2))
      ((state', rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent), (h', b.2.2)) := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have label := R.label_rerand hsym
  obtain ⟨oldL, oldR⟩ := rel.rerandOld real R
  have newL := rerandNew.new (hash := hiddenHash real R.D) (K := K) (D := R.D) (st := cL.1.2)
    (rs := a.1) (sent := sent)
  have newR := rerandNew.new (hash := hiddenHash real R.D) (K := K) (D := R.D) (st := cR.1.2)
    (rs := b.1) (sent := sent)
  have corruptL : ∀ i ∈ R.D.1, cL.1.2 i = none := fun i hi => (rel.corrupt i hi).1
  have corruptR : ∀ i ∈ R.D.1, cR.1.2 i = none := fun i hi => (rel.corrupt i hi).2
  have selfL : ∀ k x, cL.1.2 k = some x → x.ctx.self = k ∧ x.pending.2 = s.pendingWidth :=
    fun k x hx => ⟨(oldL k x hx).1, (oldL k x hx).2.1⟩
  have selfR : ∀ k y, cR.1.2 k = some y → y.ctx.self = k ∧ y.pending.2 = s.pendingWidth :=
    fun k y hy => ⟨(oldR k y hy).1, (oldR k y hy).2.1⟩
  have fullOf : ∀ k, k ∉ R.D.1 → (a.1 k).isSome → ∃ x y rzL rzR, cL.1.2 k = some x ∧
      cR.1.2 k = some y ∧ a.1 k = some rzL ∧ b.1 k = some rzR := by
    intro k hk ha
    obtain ⟨hnL, hnR, _⟩ := hab.1 k
    obtain ⟨rzL, hrL⟩ := Option.isSome_iff_exists.1 ha
    have hb : b.1 k ≠ none := fun e => by rw [hnR.1 e] at hrL; cases hrL
    obtain ⟨rzR, hrR⟩ := Option.ne_none_iff_exists'.1 hb
    have hc : cL.1.2 k ≠ none := fun e => by rw [hnL.2 (Or.inr e)] at hrL; cases hrL
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hc
    have hl := rel.live k
    rw [hx] at hl
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hl.symm
    exact ⟨x, y, rzL, rzR, hx, hy, hrL, hrR⟩
  have fullL : ∀ {j a'}, rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent j = some a' →
      ∀ k, k ∉ R.D.1 → ∃ x y rzL rzR, cL.1.2 k = some x ∧ cR.1.2 k = some y ∧
        a.1 k = some rzL ∧ b.1 k = some rzR := fun h k hk =>
    fullOf k hk (rerandNew_full h k hk)
  have fullR : ∀ {j b'}, rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent j = some b' →
      ∀ k, k ∉ R.D.1 → ∃ x y rzL rzR, cL.1.2 k = some x ∧ cR.1.2 k = some y ∧
        a.1 k = some rzL ∧ b.1 k = some rzR := fun h k hk => by
    refine fullOf k hk ?_
    have hb := rerandNew_full h k hk
    by_contra hn
    have e := (hab.1 k).2.1.2 (Option.not_isSome_iff_eq_none.1 hn)
    rw [e] at hb
    cases hb
  have abortEq : (∀ k, k ∉ R.D.1 → ∃ x y rzL rzR, cL.1.2 k = some x ∧ cR.1.2 k = some y ∧
      a.1 k = some rzL ∧ b.1 k = some rzR) → ∀ j,
      (C.parties.any fun k =>
        Msg.isAbort (rerandInbox (hiddenHash real R.D) K R.D cL.1.2 a.1 sent j k)) =
      (C.parties.any fun k =>
        Msg.isAbort (rerandInbox (hiddenHash real R.D) K R.D cR.1.2 b.1 sent j k)) := by
    intro full j
    congr 1
    funext k
    by_cases hk : k ∈ R.D.1
    · rw [rerandInbox_corrupt hk, rerandInbox_corrupt hk]
    · obtain ⟨x, y, rzL, rzR, hx, hy, hrL, hrR⟩ := full k hk
      rw [rerandInbox_honest hk hx hrL, rerandInbox_honest hk hy hrR, rerandOut_isAbort,
        rerandOut_isAbort]
  have live : ∀ j, (rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent j).isSome =
      (rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent j).isSome := by
    intro j
    cases hL : rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent j with
    | none =>
      cases hR : rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent j with
      | none => rfl
      | some b' =>
        have full := fullR hR
        obtain ⟨hj, y, rzR, hy, hrR, ab, _⟩ := rerandNew_some hR
        obtain ⟨x, _, rzL, _, hx, _, hrL, _⟩ := full j hj
        rw [rerandNew_of hj hx hrL ((abortEq full j).trans ab)] at hL
        cases hL
    | some a' =>
      have full := fullL hL
      obtain ⟨hj, x, rzL, hx, hrL, ab, _⟩ := rerandNew_some hL
      obtain ⟨_, y, _, rzR, _, hy, _, hrR⟩ := full j hj
      rw [rerandNew_of hj hy hrR ((abortEq full j).symm.trans ab)]
      rfl
  have liveAll : AllLive R.D (rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent) →
      AllLive R.D (rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent) :=
    fun h i hi => (live i).symm ▸ h i hi
  have inD : ∀ i, ∀ k ∈ R.D.1, rerandInbox (hiddenHash real R.D) K R.D cL.1.2 a.1 sent i k =
      rerandInbox (hiddenHash real R.D) K R.D cR.1.2 b.1 sent i k := fun i k hk => by
    rw [rerandInbox_corrupt hk, rerandInbox_corrupt hk]
  have inH : ∀ i k x y rzL rzR, k ∉ R.D.1 → cL.1.2 k = some x → cR.1.2 k = some y →
      a.1 k = some rzL → b.1 k = some rzR →
      rerandInbox (hiddenHash real R.D) K R.D cL.1.2 a.1 sent i k =
        rerandOut (hiddenHash real R.D) K x rzL i ∧
      rerandInbox (hiddenHash real R.D) K R.D cR.1.2 b.1 sent i k =
        rerandOut (hiddenHash real R.D) K y rzR i := fun i k x y rzL rzR hk hx hy hrL hrR =>
    ⟨rerandInbox_honest hk hx hrL, rerandInbox_honest hk hy hrR⟩
  have zadd := fun (full : ∀ k, k ∉ R.D.1 → ∃ x y rzL rzR, cL.1.2 k = some x ∧
      cR.1.2 k = some y ∧ a.1 k = some rzL ∧ b.1 k = some rzR) (i : C.Party) (hi : i ∉ R.D.1) =>
    rerandZ_add (hiddenHash real R.D) K R.D cL.1.2 cR.1.2 a.1 b.1 s.pendingWidth selfL selfR
      (fun k x y hx hy T hT => (rel.known k x y hx hy T hT).2.2.1) full
      (fun k rzL rzR hL hR => (hab.1 k).2.2 rzL rzR hL hR) i hi _ _ (inD i) (fun k x y rzL rzR hk hx hy hrL hrR => inH i k x y rzL rzR hk hx hy hrL hrR)
  have pend : (∀ k, k ∉ R.D.1 → ∃ x y rzL rzR, cL.1.2 k = some x ∧ cR.1.2 k = some y ∧
      a.1 k = some rzL ∧ b.1 k = some rzR) → ∀ i x y, cL.1.2 i = some x → cR.1.2 i = some y →
      ∀ T, ¬ KnownTo R.D.1 T → i ∈ C.holders T → ∀ g,
        x.pending.1 T g = y.pending.1 T g + offOf K cL.1.2 cR.1.2 T g := by
    intro full i x y hx hy T hT hiT g
    obtain ⟨xo, yo, _, _, hxo, hyo, _, _⟩ := full (K.owner T) (owner_honest K R.D hT)
    have off : offOf K cL.1.2 cR.1.2 T g = xo.pending.1 T g + yo.pending.1 T g := by
      simp [offOf, hxo, hyo]
    have eL := congrFun (rel.lackedL i _ x xo hx hxo T hT hiT (K.owner_held T)).2.2.1 g
    have eR := congrFun (rel.lackedR i _ y yo hy hyo T hT hiT (K.owner_held T)).2.2.1 g
    rw [off, eL, eR]
    linear_combination -(two (yo.pending.1 T g))
  have offLe : ∀ g, s.pendingWidth ≤ g → offSum K R.D cL.1.2 cR.1.2 g = 0 := fun g hg =>
    offSum_le K R.D oldL oldR hg
  obtain ⟨full₀, c1, c2, c3⟩ := rel.clear
  obtain ⟨cs, hset, hcs⟩ := rel.correct
  have leL : cL.2 ≤ (h', a.2.2) := ⟨hab.2.leL.1.trans hle, hab.2.leL.2⟩
  have leR : cR.2 ≤ (h', b.2.2) := ⟨hab.2.leR.1.trans (hab.2.hash ▸ hle), hab.2.leR.2⟩
  have fresh : ∀ {c : World hs C} {w : (StreamInput C →ₒ Bit).QueryCache},
      FreshFrom R (R.label pre) c →
      (∀ x, (w x).isSome → (c.2 x).isSome ∨ x.2.1 = R.label pre) →
      FreshFrom R (R.label (pre ++ [.rerand])) (h', w) := by
    intro c w hc hw x hx win
    rw [label]
    rcases hw x hx with h | h
    · have := hc x h win
      omega
    · omega
  exact
    { adversary := rfl
      corrupt := fun i hi => ⟨Option.eq_none_iff_forall_ne_some.2 fun a' h =>
          (rerandNew_some h).1 hi, Option.eq_none_iff_forall_ne_some.2 fun b' h =>
          (rerandNew_some h).1 hi⟩
      live := live
      scheduleL := fun i a' h => by
        obtain ⟨_, x, rz, hx, _, _, rfl⟩ := rerandNew_some h
        rw [label]
        exact (rel.scheduleL i x hx).rerand _ K hst rz _
      scheduleR := fun i b' h => by
        obtain ⟨_, y, rz, hy, _, _, rfl⟩ := rerandNew_some h
        rw [label]
        exact (rel.scheduleR i y hy).rerand _ K hst rz _
      registers := fun i a' b' ha' hb' => by
        obtain ⟨_, x, _, hx, _, _, rfl⟩ := rerandNew_some ha'
        obtain ⟨_, y, _, hy, _, _, rfl⟩ := rerandNew_some hb'
        exact rel.registers i x y hx hy
      hash := rfl
      freshL := fresh rel.freshL hab.2.newL
      freshR := fresh rel.freshR hab.2.newR
      clear := ⟨full₀, c1.mono leL, c2.mono leR, c3⟩
      known := fun i a' b' ha' hb' T hT => by
        have full := fullL ha'
        obtain ⟨hi, x, rzL, hx, hrL, _, rfl⟩ := rerandNew_some ha'
        obtain ⟨_, y, rzR, hy, hrR, _, rfl⟩ := rerandNew_some hb'
        refine sameAt_rerand _ K (rel.known i x y hx hy T hT)
          (by rw [(selfL i x hx).1, (selfR i y hy).1]) (by rw [(selfL i x hx).2, (selfR i y hy).2])
          rzL rzR _ _ (funext fun g => ?_)
        have ne : lackedTerm R.D.1 ≠ some T := fun e => lackedTerm_not_known e hT
        rw [zadd full i hi x y rzL rzR hx hy hrL hrR T g]
        simp [ne]
      lackedL := fun i j a' b' ha' hb' T hT hiT hjT => by
        have full := fullL ha'
        obtain ⟨_, x, rzx, hx, hrx, _, rfl⟩ := rerandNew_some ha'
        obtain ⟨_, x', rzx', hx', hrx', _, rfl⟩ := rerandNew_some hb'
        refine sameAt_rerand _ K (rel.lackedL i j x x' hx hx' T hT hiT hjT)
          (by rw [(selfL i x hx).1, (selfL j x' hx').1]; exact ⟨fun _ => hjT, fun _ => hiT⟩)
          (by rw [(selfL i x hx).2, (selfL j x' hx').2]) rzx rzx' _ _ ?_
        exact rerandZ_same (hiddenHash real R.D) K R.D cL.1.2 a.1
          (rerandInbox (hiddenHash real R.D) K R.D cL.1.2 a.1 sent) R.dealing.seed (R.label pre)
          s.pendingWidth a.2.2 selfL
          (fun k hk => by
            obtain ⟨x, _, rz, _, hx, _, hr, _⟩ := full k hk
            exact ⟨x, rz, hx, hr⟩)
          (fun j k x rz hk hx hr => rerandInbox_honest hk hx hr) recL i j x x' rzx rzx' hx hx'
          hrx hrx' T hT hiT hjT
      lackedR := fun i j b' b'' hb' hb'' T hT hiT hjT => by
        have full := fullR hb'
        obtain ⟨_, y, rzy, hy, hry, _, rfl⟩ := rerandNew_some hb'
        obtain ⟨_, y', rzy', hy', hry', _, rfl⟩ := rerandNew_some hb''
        refine sameAt_rerand _ K (rel.lackedR i j y y' hy hy' T hT hiT hjT)
          (by rw [(selfR i y hy).1, (selfR j y' hy').1]; exact ⟨fun _ => hjT, fun _ => hiT⟩)
          (by rw [(selfR i y hy).2, (selfR j y' hy').2]) rzy rzy' _ _ ?_
        exact rerandZ_same (hiddenHash real R.D) K R.D cR.1.2 b.1
          (rerandInbox (hiddenHash real R.D) K R.D cR.1.2 b.1 sent) R.emuSeeds (R.label pre)
          s.pendingWidth b.2.2 selfR
          (fun k hk => by
            obtain ⟨_, y, _, rz, _, hy, _, hr⟩ := full k hk
            exact ⟨y, rz, hy, hr⟩)
          (fun j k y rz hk hy hr => rerandInbox_honest hk hy hr) recR i j y y' rzy rzy' hy hy'
          hry hry' T hT hiT hjT
      deviations := fun hlive hns k g => by
        obtain ⟨i₀, hi₀⟩ := exists_honest R.D
        obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (hlive i₀ hi₀)
        have full := fullL ha₀
        have hliveR := liveAll hlive
        rcases lt_trichotomy k s.tupleCounts.length with hk | rfl | hk
        · rw [newL.deviation_lt oldL hlive hk, newR.deviation_lt oldR hliveR hk]
          exact rel.deviations (newL.allLive hlive) (newL.noSplit oldL corruptL hlive hns) k g
        · have hz := total_add R.D (rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent)
            (rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent)
            (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.z T g)).getD 0)
            (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.z T g)).getD 0)
            (fun T => if g < s.pendingWidth ∧ lackedTerm R.D.1 = some T then
              offSum K R.D cL.1.2 cR.1.2 g else 0) hlive hliveR
            (fun i hi T hiT a' b' ha' hb' => by
              obtain ⟨_, x, rzL, hx, hrL, _, rfl⟩ := rerandNew_some ha'
              obtain ⟨_, y, rzR, hy, hrR, _, rfl⟩ := rerandNew_some hb'
              rw [rerandState_tuples_at _ K x rzL _ (oldL i x hx).2.2.1,
                rerandState_tuples_at _ K y rzR _ (oldR i y hy).2.2.1]
              simp only [Option.map_some, Option.getD_some]
              rw [zadd full i hi x y rzL rzR hx hy hrL hrR T g]
              simp [hiT])
          have hx := total_add R.D (rerandNew (hiddenHash real R.D) K R.D cL.1.2 a.1 sent)
            (rerandNew (hiddenHash real R.D) K R.D cR.1.2 b.1 sent)
            (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0)
            (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0)
            (fun T => if ¬ KnownTo R.D.1 T then offOf K cL.1.2 cR.1.2 T g else 0) hlive hliveR
            (fun i hi T hiT a' b' ha' hb' => by
              obtain ⟨_, x, rzL, hx, hrL, _, rfl⟩ := rerandNew_some ha'
              obtain ⟨_, y, rzR, hy, hrR, _, rfl⟩ := rerandNew_some hb'
              rw [rerandState_tuples_at _ K x rzL _ (oldL i x hx).2.2.1,
                rerandState_tuples_at _ K y rzR _ (oldR i y hy).2.2.1]
              simp only [Option.map_some, Option.getD_some]
              by_cases hT : KnownTo R.D.1 T
              · rw [(rel.known i x y hx hy T hT).2.2.1]
                simp [hT]
              · rw [pend full i x y hx hy T hT hiT g]
                simp [hT])
          have sumX : ∑ T, (if ¬ KnownTo R.D.1 T then offOf K cL.1.2 cR.1.2 T g else 0) =
              offSum K R.D cL.1.2 cR.1.2 g := by
            rw [offSum, Finset.sum_filter]
          unfold deviation
          rw [newL.total_one oldL hlive, newR.total_one oldR hliveR, hz, hx, sumX, mul_one,
            mul_one]
          cases hl : lackedTerm R.D.1 with
          | none =>
            simp [offSum_of_none K R.D cL.1.2 cR.1.2 hl]
          | some T₀ =>
            by_cases hg : g < s.pendingWidth
            · simp only [hg, true_and, Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ,
                ite_true]
              linear_combination two (offSum K R.D cL.1.2 cR.1.2 g)
            · simp [hg, offLe g (by omega)]
        · rw [newL.deviation_gt oldL hk, newR.deviation_gt oldR hk]
      correct := ⟨cs, by
          rw [Run.clear_append]
          exact (hset.mono leL).bind (by simp only [clearStep_rerand]; exact Settled.of_pure _ _),
        fun hf => ⟨(hcs hf).1, newL.correct oldL corruptL hst (hcs hf).2.1,
          newR.correct oldR corruptR hst (hcs hf).2.2⟩⟩
      rerandomized := fun _ => ⟨offOf K cL.1.2 cR.1.2, fun i a' b' ha' hb' T hT hiT τ hτ τ' hτ' g => by
          have full := fullL ha'
          obtain ⟨_, x, rzL, hx, _, _, rfl⟩ := rerandNew_some ha'
          obtain ⟨_, y, rzR, hy, _, _, rfl⟩ := rerandNew_some hb'
          simp only [rerandState, List.getLast?_concat, Option.mem_def, Option.some.injEq] at hτ hτ'
          subst hτ hτ'
          exact pend full i x y hx hy T hT hiT g,
        fun i a' b' ha' hb' T hT hiT g => by
          have full := fullL ha'
          obtain ⟨hi, x, rzL, hx, hrL, _, rfl⟩ := rerandNew_some ha'
          obtain ⟨_, y, rzR, hy, hrR, _, rfl⟩ := rerandNew_some hb'
          change rerandZ _ K x rzL _ T g = rerandZ _ K y rzR _ T g + _
          rw [zadd full i hi x y rzL rzR hx hy hrL hrR T g]
          by_cases hg : g < s.pendingWidth
          · simp [hiT, hg, offSum]
          · have z : (∑ T' ∈ Finset.univ.filter fun T' : C.Term => ¬ KnownTo R.D.1 T',
                offOf K cL.1.2 cR.1.2 T' g) = 0 := offLe g (by omega)
            simp [hg, z]⟩
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := by
        refine Views.step (fun T => ((List.range s.pendingWidth).filter fun g =>
            (filler K .peer T g).isSome).length) rel.views (fun T n hn => ?_) (fun i a' h => ?_)
            (fun i b' h => ?_)
        · have le := List.length_filter_le (fun g => (filler K .peer T g).isSome)
            (List.range s.pendingWidth)
          rw [List.length_range] at le
          simp only [Sym.historyBound, Sym.tupleCounts, Sym.pendingWidth, Sym.circuits, hst]
            at hn le ⊢
          simp at hn le ⊢
          omega
        · obtain ⟨_, x, rz, hx, _, _, rfl⟩ := rerandNew_some h
          obtain ⟨hself, hpw⟩ := selfL i x hx
          exact ⟨x, hx, fun T hT => by
            simp only [rerandState, hself, hT, ↓reduceIte, List.length_append,
              length_flatMap_bitCodec, hpw]⟩
        · obtain ⟨_, y, rz, hy, _, _, rfl⟩ := rerandNew_some h
          obtain ⟨hself, hpw⟩ := selfR i y hy
          exact ⟨y, hy, fun T hT => by
            simp only [rerandState, hself, hT, ↓reduceIte, List.length_append,
              length_flatMap_bitCodec, hpw]⟩
      recordedL := recordedCopies_rerand (hiddenHash real R.D) K R.D sent rel.recordedL
        s.pendingWidth selfL rel.views.lengthsL agreeL
      recordedR := recordedCopies_rerand (hiddenHash real R.D) K R.D sent rel.recordedR
        s.pendingWidth selfR rel.views.lengthsR agreeR
      tailsR := rel.tailsR.append fun i b' h => by
        obtain ⟨_, y, rz, hy, _, _, rfl⟩ := rerandNew_some h
        exact ⟨y, _, hy, rfl, fun T g (hg : y.pending.2 ≤ g) =>
          ⟨(rel.scheduleR i y hy).2.2.2.2.2.2.2.2.2 T g hg, by simp [rerandZ, hg]⟩⟩ }

end Relation

/-! ## The contract -/

section Contract

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The contract of `rerand`, in each reshare mode. -/
theorem rerandContract [Fintype E] (streams : StreamsSettle hs C real) (mode : ReshareMode) :
    RerandContract real K mode P := by
  intro R proper s s' pre next path hsym net admits
  obtain ⟨net₀, rfl⟩ := admits
  intro (cL : Cut C P (World hs C) net₀.State) (cR : Cut C P (World hs C) net₀.State) h fuel
    hfuel
  obtain ⟨s₀, hs₀, rel⟩ := h
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .selected ∧ ({ s₀ with stage := Stage.rerandomized } : Sym) = s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have one : 1 ≤ fuel := by
    have h := hfuel
    simp only [Program.rounds, Program.sumFrom, Instr.rounds, next] at h
    simpa using h
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  have window := R.window_of_path proper hs₀ path
  have schedL : ∀ i x, cL.1.2 i = some x →
      x.ctx = contextOf i (keysOn R.param R.dealing.seed R.dealing.pair i) ∧
        x.run.label = R.label pre ∧ x.pending.2 = s₀.pendingWidth := fun i x hx =>
    ⟨(rel.scheduleL i x hx).1, (rel.scheduleL i x hx).2.2.2.2.2.2.2.1,
      (rel.scheduleL i x hx).2.2.2.2.2.1⟩
  have schedR : ∀ i x, cR.1.2 i = some x →
      x.ctx = contextOf i (keysOn R.param R.emuSeeds R.emuPairs i) ∧
        x.run.label = R.label pre ∧ x.pending.2 = s₀.pendingWidth := fun i x hx =>
    ⟨(rel.scheduleR i x hx).1, (rel.scheduleR i x hx).2.2.2.2.2.2.2.1,
      (rel.scheduleR i x hx).2.2.2.2.2.1⟩
  show Transports 0 (R.Rel real net₀.State (pre ++ [.rerand]))
    (phase worldRoles R.D (liftNet net₀) (k + 1)
      (Program.exec (hiddenHash real R.D) K mode none [.rerand]) cL)
    (phase worldRoles R.D (liftNet net₀) (k + 1)
      (Program.exec (hiddenHash real R.D) K mode (some ⟨R.D, R.shifts⟩) [.rerand]) cR)
  refine rerand_of_draws real K mode R pre net₀ k cL cR
    (fun a b => DrawsMid R (rerandPad K R.D cL.1.2 cR.1.2) (R.label pre) s₀.pendingWidth cL cR a b ∧
      ((∀ i rz, a.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
        ∀ g < s₀.pendingWidth,
          a.2.2 (cell (.term T) (R.dealing.seed T) (R.label pre) g) = some (rz.1 T g)) ∧
        ∀ i j rz rz', a.1 i = some rz → a.1 j = some rz' → ∀ T, i ∈ C.holders T →
          j ∈ C.holders T → T ∉ filledTerms K → ∀ g < s₀.pendingWidth, rz.1 T g = rz'.1 T g) ∧
      ((∀ i rz, b.1 i = some rz → ∀ T, i ∈ C.holders T → Hidden R.D (.term T) →
        ∀ g < s₀.pendingWidth,
          b.2.2 (cell (.term T) (R.emuSeeds T) (R.label pre) g) = some (rz.1 T g)) ∧
        ∀ i j rz rz', b.1 i = some rz → b.1 j = some rz' → ∀ T, i ∈ C.holders T →
          j ∈ C.holders T → T ∉ filledTerms K → ∀ g < s₀.pendingWidth, rz.1 T g = rz'.1 T g))
    rel.adversary ?_
    (fun a b hab => ⟨fun h i hi => (hab.1.1 i).2.1.2 (h i hi),
      fun h i hi => (hab.1.1 i).2.1.1 (h i hi)⟩)
    (fun a b hab => rerand_messages real K R rel a b hab.1) (fun a b hab => hab.1.2.hash)
    (fun a b hab _ => ⟨_, symFrom_append_single hs₀ next,
      rel.rerandDead real R hs₀ hst cL.1.1 a.2 b.2 hab.1.2⟩)
    (fun a b hab state' sent h' hle => ⟨_, symFrom_append_single hs₀ next,
      rel.rerand real K R hs₀ hst a b hab.1 hab.2.1.1 hab.2.2.1 hab.2.1.2 hab.2.2.2 state' sent
        h' hle⟩)
  exact transports_support (rerandLocals_transports real K R rel window _) _ _
    (fun z hz => ⟨(rerandLocals_record real K R.D R.dealing.seed R.dealing.pair (R.label pre)
      s₀.pendingWidth cL.1.2 schedL cL.2 z hz).1,
      rerandLocals_agree real streams K R.D R.dealing.seed R.dealing.pair (R.label pre)
        s₀.pendingWidth cL.1.2 schedL cL.2 z hz⟩)
    (fun z hz => ⟨(rerandLocals_record real K R.D R.emuSeeds R.emuPairs (R.label pre)
      s₀.pendingWidth cR.1.2 schedR cR.2 z hz).1,
      rerandLocals_agree real streams K R.D R.emuSeeds R.emuPairs (R.label pre)
        s₀.pendingWidth cR.1.2 schedR cR.2 z hz⟩)

end Contract

end ThresholdLeanXmss.Mpc

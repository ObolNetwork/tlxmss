module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Multiplication.AndRel
public import ThresholdLeanXmssDkg.Proofs.Mpc.CountZero

/-!
# The states after the two rounds of `and` in the collector mode

The inboxes of the two rounds, the new states, the schedule after `and`, and the clauses of the
relation after `and` that follow from them.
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

section Rounds

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) (D : Coalition C)

/-- The inbox of operator `j` in the first round of `and`. -/
def andInbox1 (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent1 : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox D sent1 (fun k => firstStep (hs := StreamWorld hs C) (α := ExecState C P)
    ((cutTwo (andLoc (E := E) real D) (andOut1 K) st).2 k) (rs k)) j

/-- The results of the first round of `and`. -/
def andMids (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent1 : C.Party → C.Party → Option (Msg E)) : C.Party → Option (PrssOutput C Bit × Mail C E) :=
  firstMids D (andLoc (E := E) real D) (andOut1 K) st rs sent1

/-- The inbox of operator `j` in the second round of `and`. -/
def andInbox2 (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
    (sent1 sent2 : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox D sent2 (fun k => roundStep
    ((cutRound (secondLoc (andLoc (E := E) real D)) (andOut2 K)
      (fun s r inbox => pure (andPost real K D s r inbox)) st).2.1 k)
    ((cutRound (secondLoc (andLoc (E := E) real D)) (andOut2 K)
      (fun s r inbox => pure (andPost real K D s r inbox)) st).2.2 k)
    (andMids real K D st rs sent1 k)) j

variable {real K D}

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem andInbox1_corrupt {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∈ D.1) : andInbox1 real K D st rs sent1 j k = sent1 k j := by
  simp [andInbox1, roundInbox, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In the first round, the inbox contains the outgoing contribution of each live honest sender
with draws. -/
theorem andInbox1_honest {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} {x : ExecState C P} {rz : PrssOutput C Bit} (hk : k ∉ D.1)
    (hx : st k = some x) (hr : rs k = some rz) :
    andInbox1 real K D st rs sent1 j k = andOut1 K x rz j := by
  simp [andInbox1, roundInbox, hk, hr, firstStep, roundStep, Step.delivered, cutTwo, hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem andInbox2_corrupt {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∈ D.1) : andInbox2 real K D st rs sent1 sent2 j k = sent2 k j := by
  simp [andInbox2, roundInbox, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In the second round, the inbox contains the forwarding message of each honest sender that
passed the first round. -/
theorem andInbox2_honest {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} {x : ExecState C P} {m : PrssOutput C Bit × Mail C E} (hk : k ∉ D.1)
    (hx : st k = some x) (hm : andMids real K D st rs sent1 k = some m) :
    andInbox2 real K D st rs sent1 sent2 j k = andOut2 K x m j := by
  simp [andInbox2, roundInbox, hk, hm, roundStep, Step.delivered, cutRound, hx]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem andInbox2_abort {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    {j k : C.Party} (hk : k ∉ D.1) (hm : andMids real K D st rs sent1 k = none) :
    andInbox2 real K D st rs sent1 sent2 j k = some .abort := by
  simp [andInbox2, roundInbox, hk, hm, roundStep, Step.delivered]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A collector's ordinary second-round message contains no abort. -/
theorem andOut2_isAbort (x : ExecState C P) (m : PrssOutput C Bit × Mail C E) (j : C.Party) :
    Msg.isAbort (andOut2 (E := E) K x m j) = false := by
  unfold andOut2
  split_ifs <;> rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A result of the first round is the draws and the inbox of an honest operator with no abort
frame. -/
private theorem andMids_some {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {m : PrssOutput C Bit × Mail C E}
    (h : andMids real K D st rs sent1 j = some m) :
    j ∉ D.1 ∧ ∃ rz, rs j = some rz ∧
      (C.parties.any fun k => Msg.isAbort (andInbox1 real K D st rs sent1 j k)) = false ∧
      m = (rz, andInbox1 real K D st rs sent1 j) := by
  unfold andMids firstMids midOf at h
  cases hr : rs j with
  | none => simp [hr] at h
  | some rz =>
    simp only [hr] at h
    split_ifs at h with hj ab
    first
      | (cases h; done)
      | exact ⟨hj, rz, rfl, Bool.eq_false_iff.2 ab, (Option.some.inj h).symm⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A new state is the state after `and` of an honest operator with a state and a result of the
first round, with no abort frame in its second inbox. -/
theorem andNew_some {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {a' : ExecState C P} (h : andNew real K D st rs sent1 sent2 j = some a') :
    j ∉ D.1 ∧ ∃ x m, st j = some x ∧ andMids real K D st rs sent1 j = some m ∧
      (C.parties.any fun k => Msg.isAbort (andInbox2 real K D st rs sent1 sent2 j k)) = false ∧
      a' = andState (hiddenHash real D) K .collector x
        (andZ K x m.1 m.2 (andInbox2 real K D st rs sent1 sent2 j)) := by
  unfold andNew roundState at h
  cases hm : andMids real K D st rs sent1 j with
  | none =>
    unfold andMids at hm
    simp [hm] at h
  | some m =>
    cases hx : st j with
    | none =>
      unfold andMids at hm
      simp [hm, hx] at h
    | some x =>
      unfold andMids at hm
      simp only [hm, hx] at h
      split_ifs at h with hj ab
      first
        | (cases h; done)
        | exact ⟨hj, x, m, rfl, rfl, Bool.eq_false_iff.2 ab, (Option.some.inj h).symm⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest operator with no result of the first round sends abort frames, so no operator gets
a new state. -/
private theorem andNew_full {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {a' : ExecState C P} (h : andNew real K D st rs sent1 sent2 j = some a') :
    ∀ k, k ∉ D.1 → (andMids real K D st rs sent1 k).isSome := by
  intro k hk
  obtain ⟨_, _, _, _, _, ab, _⟩ := andNew_some h
  by_contra hn
  have hnone := Option.not_isSome_iff_eq_none.1 hn
  have : (C.parties.any fun k =>
      Msg.isAbort (andInbox2 real K D st rs sent1 sent2 j k)) = true :=
    List.any_eq_true.2 ⟨k, by simp [Committee.parties], by rw [andInbox2_abort hk hnone]; rfl⟩
  rw [this] at ab
  cases ab

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A live honest operator that passed the first round installs its product sharing when its
second inbox has no abort. -/
theorem andNew_of {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    {j : C.Party} {x : ExecState C P} {m : PrssOutput C Bit × Mail C E} (hj : j ∉ D.1)
    (hx : st j = some x) (hm : andMids real K D st rs sent1 j = some m)
    (ab : (C.parties.any fun k =>
      Msg.isAbort (andInbox2 real K D st rs sent1 sent2 j k)) = false) :
    andNew real K D st rs sent1 sent2 j = some (andState (hiddenHash real D) K .collector x
      (andZ K x m.1 m.2 (andInbox2 real K D st rs sent1 sent2 j))) := by
  unfold andNew roundState
  unfold andMids at hm
  simp only [hm, hx]
  split_ifs
  all_goals first
    | rfl

    | exact absurd ‹_ = true› (Bool.eq_false_iff.1 ab)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest operator aborts in the second round exactly when it has no result of the first. -/
private theorem andInbox2_isAbort {st : C.Party → Option (ExecState C P)}
    {rs : C.Party → Option (PrssOutput C Bit)} {sent1 sent2 : C.Party → C.Party → Option (Msg E)}
    (hst : ∀ k m, andMids real K D st rs sent1 k = some m → (st k).isSome) (j : C.Party)
    {k : C.Party} (hk : k ∉ D.1) :
    Msg.isAbort (andInbox2 real K D st rs sent1 sent2 j k) =
      (andMids real K D st rs sent1 k).isNone := by
  cases hm : andMids real K D st rs sent1 k with
  | none => rw [andInbox2_abort hk hm]; rfl
  | some m =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (hst k m hm)
    rw [andInbox2_honest hk hx hm, andOut2_isAbort]
    rfl

end Rounds

/-! ## The schedule after `and` -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Executing an AND layer below the circuit depth advances the schedule for either reshare
mode. -/
theorem Scheduled.and [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (K : Constants C E) {s : Sym} {label : ℕ} {ctx : Context C} {x : ExecState C P}
    (h : Scheduled s label ctx x) (hst : s.stage = .inputs ∨ s.stage = .layers)
    (hd : s.layers < depth s.circuits) (mode : ReshareMode) (z : Shares C Bit) :
    Scheduled { s with stage := .layers, layers := s.layers + 1 } (label + 1) ctx
      (andState hash K mode x z) := by
  have count := h.andCount
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9, h10, h11⟩ := h
  have w0 : s.pendingWidth = 0 := by rcases hst with e | e <;> simp [Sym.pendingWidth, e]
  refine ⟨h1, h2, by simp [andState, h3], by simp [andState, h4], ?_, ?_, ?_,
    by simp [andState, h9], h10, h11⟩
  · show (x.tuples ++ [(⟨andX K x, andY K x, z, Mpc.andCount x, mode⟩ : Tuple C)]).map (·.count) = _
    rw [List.map_append, h5, count]
    have m0 : min s.layers (depth s.circuits) = s.layers := by omega
    have m1 : min (s.layers + 1) (depth s.circuits) = s.layers + 1 := by omega
    rcases hst with e | e <;> simp [Sym.tupleCounts, Sym.circuits, e] <;>
      simp [Sym.circuits] at m0 m1 <;> simp [m0, m1, List.range_succ]
  · show x.pending.2 = _
    rw [h6, w0]
    simp [Sym.pendingWidth]
  · intro _
    exact h7 w0

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem tupleCounts_and {s : Sym} (hst : s.stage = .inputs ∨ s.stage = .layers)
    (hd : s.layers < depth s.circuits) :
    ({ s with stage := .layers, layers := s.layers + 1 } : Sym).tupleCounts =
      s.tupleCounts ++ [(layerGates s.circuits s.layers).length] := by
  symm
  have m0 : min s.layers (depth s.circuits) = s.layers := by omega
  have m1 : min (s.layers + 1) (depth s.circuits) = s.layers + 1 := by omega
  rcases hst with e | e <;> simp [Sym.tupleCounts, Sym.circuits, e] <;>
    simp [Sym.circuits] at m0 m1 <;> simp [m0, m1, List.range_succ]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The views after `and` before the depth. Each holder of `T` appends one bit for each gate that
the reshare in `mode` fills in `T`. -/
theorem Views.and [Field E] [Algebra Bit E]
    (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C))) (K : Constants C E)
    (mode : ReshareMode) {s : Sym} {stL stR stL' stR' : C.Party → Option (ExecState C P)}
    (h : Views s stL stR) (hst : s.stage = .inputs ∨ s.stage = .layers)
    (hd : s.layers < depth s.circuits)
    (hL : ∀ i a', stL' i = some a' → ∃ x z, stL i = some x ∧ x.ctx.self = i ∧
      andCount x = (layerGates s.circuits s.layers).length ∧ a' = andState hash K mode x z)
    (hR : ∀ i a', stR' i = some a' → ∃ x z, stR i = some x ∧ x.ctx.self = i ∧
      andCount x = (layerGates s.circuits s.layers).length ∧ a' = andState hash K mode x z) :
    Views { s with stage := .layers, layers := s.layers + 1 } stL' stR' := by
  have hist : ∀ (i : C.Party) (x : ExecState C P) (z : Shares C Bit), x.ctx.self = i →
      andCount x = (layerGates s.circuits s.layers).length → ∀ T, i ∈ C.holders T →
      ((andState hash K mode x z).run.history T).length = (x.run.history T).length +
        ((List.range (layerGates s.circuits s.layers).length).filter fun g =>
          (filler K mode T g).isSome).length := by
    intro i x z hself hcount T hT
    simp only [andState, hself, hT, ↓reduceIte, List.length_append, length_flatMap_bitCodec,
      hcount]
  refine Views.step (fun T => ((List.range (layerGates s.circuits s.layers).length).filter
      fun g => (filler K mode T g).isSome).length) h (fun T n hn => ?_) (fun i a' h' => ?_)
      (fun i a' h' => ?_)
  · have le := List.length_filter_le (fun g => (filler K mode T g).isSome)
      (List.range (layerGates s.circuits s.layers).length)
    rw [List.length_range] at le
    have ne : s.stage ≠ .checked := by rcases hst with e | e <;> simp [e]
    simp only [Sym.historyBound, ne, ↓reduceIte, reduceCtorEq, tupleCounts_and hst hd,
      List.sum_append, List.sum_cons, List.sum_nil] at hn ⊢
    omega
  · obtain ⟨x, z, hx, hself, hcount, rfl⟩ := hL i a' h'
    exact ⟨x, hx, hist i x z hself hcount⟩
  · obtain ⟨x, z, hx, hself, hcount, rfl⟩ := hR i a' h'
    exact ⟨x, hx, hist i x z hself hcount⟩

/-! ## The relation after the collector exchanges -/

section Clauses

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The setting of the relation after the two rounds of `and`. -/
private def AndSetting (R : Run C P) (pre : Program P) (s : Sym) {σ : Type}
    (cL cR : Cut C P (World hs C) σ)
    (a b : (C.Party → Option (PrssOutput C Bit)) × World hs C) : Prop :=
  pre.symFrom Sym.start = some s ∧ (s.stage = .inputs ∨ s.stage = .layers) ∧
    s.layers < depth s.circuits ∧ Related real R pre s cL cR ∧ AndMid K R pre s cL cR a b

/-- The clause `known` after the two rounds. -/
private def AndKnownAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ} a b,
    AndSetting real K R pre s cL cR a b → ∀ sent1 sent2 i a' b',
      andNew real K R.D cL.1.2 a.1 sent1 sent2 i = some a' →
      andNew real K R.D cR.1.2 b.1 sent1 sent2 i = some b' →
      ∀ T, KnownTo R.D.1 T → SameAt T a' b'

/-- The clauses `lackedL` and `lackedR` after the two rounds. -/
private def AndLackedAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ} a b,
    AndSetting real K R pre s cL cR a b → ∀ sent1 sent2,
      (∀ i j a' b', andNew real K R.D cL.1.2 a.1 sent1 sent2 i = some a' →
        andNew real K R.D cL.1.2 a.1 sent1 sent2 j = some b' → ∀ T, ¬ KnownTo R.D.1 T →
        i ∈ C.holders T → j ∈ C.holders T → SameAt T a' b') ∧
      (∀ i j a' b', andNew real K R.D cR.1.2 b.1 sent1 sent2 i = some a' →
        andNew real K R.D cR.1.2 b.1 sent1 sent2 j = some b' → ∀ T, ¬ KnownTo R.D.1 T →
        i ∈ C.holders T → j ∈ C.holders T → SameAt T a' b')

/-- The clause `deviations` after the two rounds. -/
private def AndDeviationsAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ} a b,
    AndSetting real K R pre s cL cR a b → ∀ sent1 sent2,
      AllLive R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2) →
      NoSplit (andNew real K R.D cL.1.2 a.1 sent1 sent2) → ∀ k g,
        deviation R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2) k g =
          deviation R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2) k g

/-- The sharing part of the clause `correct` after the two rounds. -/
private def AndCorrectAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ} a b,
    AndSetting real K R pre s cL cR a b → ∀ sent1 sent2 (cs : ClearState P),
      cs.failed = false → cs.layer = s.layers → cs.circuits = s.circuits →
      Correct R.D cL.1.2 s cs.wires cs.pending.1 → Correct R.D cR.1.2 s cs.shadow cs.pending.2 →
      Correct R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2)
          { s with stage := .layers, layers := s.layers + 1 } (andClear cs).wires
          (andClear cs).pending.1 ∧
        Correct R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2)
          { s with stage := .layers, layers := s.layers + 1 } (andClear cs).shadow
          (andClear cs).pending.2

/-- The clauses `recordedL` and `recordedR` after the two rounds. -/
private def AndRecordedAfter (P : Type) : Prop :=
  ∀ (R : Run C P) {σ : Type} {pre : Program P} {s : Sym} {cL cR : Cut C P (World hs C) σ} a b,
    AndSetting real K R pre s cL cR a b →
    HoldersAgree (layerGates s.circuits s.layers).length a.1 →
    HoldersAgree (layerGates s.circuits s.layers).length b.1 → ∀ sent1 sent2,
      RecordedCopies (andNew real K R.D cL.1.2 a.1 sent1 sent2) ∧
        RecordedCopies (andNew real K R.D cR.1.2 b.1 sent1 sent2)

/-- The state conditions for shares, tuples and views imply the relation after both collector
exchanges. -/
private theorem andCollectorAfter_of (known : AndKnownAfter real K P) (lacked : AndLackedAfter real K P)
    (deviations : AndDeviationsAfter real K P) (correct : AndCorrectAfter real K P)
    (recorded : AndRecordedAfter real K P) :
    AndCollectorAfter real K P := by
  intro R σ pre s cL cR hsym hst hd rel a b hab agreeL agreeR state' sent1 sent2 h' hle
  have set : AndSetting real K R pre s cL cR a b := ⟨hsym, hst, hd, rel, hab⟩
  have label := R.label_and_lt hsym hd
  have midL : ∀ k m, andMids real K R.D cL.1.2 a.1 sent1 k = some m → (cL.1.2 k).isSome := by
    intro k m hm
    obtain ⟨_, rz, hr, _⟩ := andMids_some hm
    by_contra no
    have := (hab.1.1 k).1.2 (Or.inr (Option.not_isSome_iff_eq_none.1 no))
    rw [this] at hr
    cases hr
  have midR : ∀ k m, andMids real K R.D cR.1.2 b.1 sent1 k = some m → (cR.1.2 k).isSome := by
    intro k m hm
    obtain ⟨_, rz, hr, _⟩ := andMids_some hm
    have ha : a.1 k ≠ none := fun e => by rw [(hab.1.1 k).2.1.2 e] at hr; cases hr
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
    rw [← rel.live k]
    by_contra no
    have := (hab.1.1 k).1.2 (Or.inr (Option.not_isSome_iff_eq_none.1 no))
    rw [this] at hr'
    cases hr'
  have someOf : ∀ (c : (C.Party → Option (PrssOutput C Bit)))
      (st : C.Party → Option (ExecState C P)),
      (∀ k, c k = none ↔ (k ∈ R.D.1 ∨ st k = none)) → ∀ k r, c k = some r → (st k).isSome := by
    intro c st h k r hr
    by_contra no
    have := (h k).2 (Or.inr (Option.not_isSome_iff_eq_none.1 no))
    rw [this] at hr
    cases hr
  have mids : ∀ k, (andMids real K R.D cL.1.2 a.1 sent1 k).isSome =
      (andMids real K R.D cR.1.2 b.1 sent1 k).isSome := fun k =>
    firstMids_isSome K R.D (andLoc (E := E) real R.D) cL.1.2 cR.1.2 a.1 b.1
      (fun k => ⟨fun e => (hab.1.1 k).2.1.2 e, fun e => (hab.1.1 k).2.1.1 e⟩)
      (someOf a.1 cL.1.2 (fun k => (hab.1.1 k).1))
      (fun k r hr => by
        have ha : a.1 k ≠ none := fun e => by rw [(hab.1.1 k).2.1.2 e] at hr; cases hr
        obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
        rw [← rel.live k]
        exact someOf a.1 cL.1.2 (fun k => (hab.1.1 k).1) k r' hr') sent1 k
  have test : ∀ j, (C.parties.any fun k =>
        Msg.isAbort (andInbox2 real K R.D cL.1.2 a.1 sent1 sent2 j k)) =
      (C.parties.any fun k => Msg.isAbort (andInbox2 real K R.D cR.1.2 b.1 sent1 sent2 j k)) := by
    intro j
    congr 1
    funext k
    by_cases hk : k ∈ R.D.1
    · rw [andInbox2_corrupt hk, andInbox2_corrupt hk]
    · rw [andInbox2_isAbort midL j hk, andInbox2_isAbort midR j hk]
      have e := mids k
      revert e
      cases andMids real K R.D cL.1.2 a.1 sent1 k <;>
        cases andMids real K R.D cR.1.2 b.1 sent1 k <;> simp
  have live : ∀ j, (andNew real K R.D cL.1.2 a.1 sent1 sent2 j).isSome =
      (andNew real K R.D cR.1.2 b.1 sent1 sent2 j).isSome := by
    intro j
    cases hL : andNew real K R.D cL.1.2 a.1 sent1 sent2 j with
    | none =>
      cases hR : andNew real K R.D cR.1.2 b.1 sent1 sent2 j with
      | none => rfl
      | some b' =>
        obtain ⟨hj, y, m', hy, hm', ab, _⟩ := andNew_some hR
        obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((mids j).trans (by rw [hm']; rfl))
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (midL j m hm)
        rw [andNew_of hj hx hm ((test j).trans ab)] at hL
        cases hL
    | some a' =>
      obtain ⟨hj, x, m, hx, hm, ab, _⟩ := andNew_some hL
      obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 ((mids j).symm.trans (by rw [hm]; rfl))
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (midR j m' hm')
      rw [andNew_of hj hy hm' ((test j).symm.trans ab)]
      rfl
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
  exact
    { adversary := rfl
      corrupt := fun i hi => ⟨Option.eq_none_iff_forall_ne_some.2 fun a' h =>
          (andNew_some h).1 hi, Option.eq_none_iff_forall_ne_some.2 fun b' h =>
          (andNew_some h).1 hi⟩
      live := live
      scheduleL := fun i a' h => by
        obtain ⟨_, x, m, hx, _, _, rfl⟩ := andNew_some h
        rw [label]
        exact (rel.scheduleL i x hx).and _ K hst hd _ _
      scheduleR := fun i b' h => by
        obtain ⟨_, y, m, hy, _, _, rfl⟩ := andNew_some h
        rw [label]
        exact (rel.scheduleR i y hy).and _ K hst hd _ _
      registers := fun i a' b' ha' hb' => by
        obtain ⟨_, x, _, hx, _, _, rfl⟩ := andNew_some ha'
        obtain ⟨_, y, _, hy, _, _, rfl⟩ := andNew_some hb'
        exact rel.registers i x y hx hy
      hash := rfl
      freshL := fresh rel.freshL hab.1.2.newL
      freshR := fresh rel.freshR hab.1.2.newR
      clear := ⟨full₀, c1.mono leL, c2.mono leR, c3⟩
      known := known R a b set sent1 sent2
      lackedL := (lacked R a b set sent1 sent2).1
      lackedR := (lacked R a b set sent1 sent2).2
      deviations := deviations R a b set sent1 sent2
      correct := ⟨andClear cs, by
          rw [Run.clear_append]
          exact (hset.mono leL).bind (by simp only [clearStep_and]; exact Settled.of_pure _ _),
        fun hf => by
          rw [andClear_failed] at hf
          exact ⟨by rw [andClear_circuits]; exact (hcs hf).1,
            correct R a b set sent1 sent2 cs hf (R.clear_layer real hset hsym hf) (hcs hf).1
              (hcs hf).2.1 (hcs hf).2.2⟩⟩
      rerandomized := fun h => by simp at h
      checked := fun h => by simp at h
      cleanChecked := fun h => by simp at h
      views := Views.and _ K .collector rel.views hst hd
        (fun i a' h => by
          obtain ⟨_, x, _, hx, _, _, rfl⟩ := andNew_some h
          exact ⟨x, _, hx, by rw [(rel.scheduleL i x hx).1]; rfl, (rel.scheduleL i x hx).andCount,
            rfl⟩)
        (fun i b' h => by
          obtain ⟨_, y, _, hy, _, _, rfl⟩ := andNew_some h
          exact ⟨y, _, hy, by rw [(rel.scheduleR i y hy).1]; rfl, (rel.scheduleR i y hy).andCount,
            rfl⟩)
      recordedL := (recorded R a b set agreeL agreeR sent1 sent2).1
      recordedR := (recorded R a b set agreeL agreeR sent1 sent2).2
      tailsR := rel.tailsR.append fun i b' h => by
        obtain ⟨_, y, _, hy, _, _, rfl⟩ := andNew_some h
        exact ⟨y, _, hy, rfl, fun T g hg => ⟨andX_past K y T hg, andZ_past K y _ _ _ T hg⟩⟩ }

end Clauses

/-! ## The copies after `and` -/

section Copies

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem zipIdx_map_proj {α β γ : Type} (l : List α) (f : α → β) (G : β → ℕ → γ) :
    l.zipIdx.map (fun p => G (f p.1) p.2) = (l.map f).zipIdx.map (fun p => G p.1 p.2) := by
  rw [List.zipIdx_map, List.map_map]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The copies of a term after `and`, from the copies before and the same new copy. -/
theorem sameAt_andState {T : C.Term} {x y : ExecState C P} (h : SameAt T x y)
    (held : x.ctx.self ∈ C.holders T ↔ y.ctx.self ∈ C.holders T)
    (gates : andGates x = andGates y) (mode : ReshareMode) (zx zy : Shares C Bit)
    (hz : zx T = zy T) :
    SameAt T (andState hash K mode x zx) (andState hash K mode y zy) := by
  have count : Mpc.andCount x = Mpc.andCount y := by
    unfold Mpc.andCount
    rw [gates]
  refine ⟨?_, List.rel_append h.2.1 (List.Forall₂.cons
    ⟨andX_congr K gates h.1, andY_congr K gates h.1, hz⟩ List.Forall₂.nil), h.2.2.1, ?_⟩
  · show (x.blocks.zipIdx.map fun p (T' : C.Term) => p.1 T' ++
        (((andGates x).zipIdx.filter (·.1.1 = p.2)).map fun q => zx T' q.2)).map (· T) =
      (y.blocks.zipIdx.map fun p (T' : C.Term) => p.1 T' ++
        (((andGates y).zipIdx.filter (·.1.1 = p.2)).map fun q => zy T' q.2)).map (· T)
    rw [List.map_map, List.map_map]
    have e := zipIdx_map_proj x.blocks (· T) fun v k =>
      v ++ (((andGates x).zipIdx.filter (·.1.1 = k)).map fun q => zx T q.2)
    have e' := zipIdx_map_proj y.blocks (· T) fun v k =>
      v ++ (((andGates y).zipIdx.filter (·.1.1 = k)).map fun q => zy T q.2)
    refine (e.trans ?_).trans e'.symm
    rw [h.1, gates, hz]
  · show (if x.ctx.self ∈ C.holders T then _ else _) = (if y.ctx.self ∈ C.holders T then _ else _)
    by_cases hx : x.ctx.self ∈ C.holders T
    · rw [ite_eq_left hx, ite_eq_left (held.1 hx), h.2.2.2, hz, count]
    · rw [ite_eq_right hx, ite_eq_right (fun hy => hx (held.2 hy)), h.2.2.2]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- After the round of `and`, in each reshare mode. Each value that the reshare fills is in the
view, and `pair` gives the equal values at the other positions. -/
theorem recordedCopies_and (mode : ReshareMode) {st os : C.Party → Option (ExecState C P)}
    (h : RecordedCopies st) (self : ∀ k x, st k = some x → x.ctx.self = k)
    (lengths : ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length)
    (gates : ∀ i j x y, st i = some x → st j = some y → andGates x = andGates y)
    (pair : ∀ i j a' b', os i = some a' → os j = some b' → ∃ x y zx zy, st i = some x ∧
      st j = some y ∧ a' = andState hash K mode x zx ∧ b' = andState hash K mode y zy ∧
      ∀ T, i ∈ C.holders T → j ∈ C.holders T → ∀ g,
        ¬ (g < Mpc.andCount x ∧ (filler K mode T g).isSome = true) → zx T g = zy T g) :
    RecordedCopies os := by
  intro i j a' b' ha' hb' T hi hj hh
  obtain ⟨x, y, zx, zy, hx, hy, rfl, rfl, unrecorded⟩ := pair i j a' b' ha' hb'
  have count : Mpc.andCount x = Mpc.andCount y := by
    unfold Mpc.andCount
    rw [gates i j x y hx hy]
  change (if x.ctx.self ∈ C.holders T then _ else _) =
    (if y.ctx.self ∈ C.holders T then _ else _) at hh
  rw [self i x hx, self j y hy, ite_eq_left hi, ite_eq_left hj, ← count] at hh
  obtain ⟨old, new⟩ := List.append_inj hh (lengths i j x y hx hy T hi hj)
  have single : ∀ (f : ℕ → Bit) (l : List ℕ), l.flatMap (fun x => [f x]) = l.map f := by
    intro f l
    induction l with
    | nil => rfl
    | cons a l ih => simp [ih]
  simp only [bitCodec, Function.comp_def, single] at new
  refine sameAt_andState hash K (h i j x y hx hy T hi hj old)
    (by rw [self i x hx, self j y hy]; exact ⟨fun _ => hj, fun _ => hi⟩) (gates i j x y hx hy)
    mode zx zy (funext fun g => ?_)
  by_cases rec : g < Mpc.andCount x ∧ (filler K mode T g).isSome = true
  · exact (List.map_inj_left.1 new) g (List.mem_filter.2 ⟨List.mem_range.2 rec.1, rec.2⟩)
  · exact unrecorded T hi hj g rec

end Copies

section Known

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- An honest operator with draws has states in the two runs and draws in the emulated run. -/
theorem and_stOf (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C} {pad : KeyName C → ℕ → Bit}
    {N : ℕ} (hab : DrawsMid R pad (R.label pre) N cL cR a b) {k : C.Party}
    {r : PrssOutput C Bit} (hr : a.1 k = some r) :
    ∃ xa xb rzR, cL.1.2 k = some xa ∧ cR.1.2 k = some xb ∧ b.1 k = some rzR ∧ k ∉ R.D.1 := by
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

/-- The same honest operators pass the first round in the two runs. -/
private theorem and_mids_isSome (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C} {pad : KeyName C → ℕ → Bit}
    {N : ℕ} (hab : DrawsMid R pad (R.label pre) N cL cR a b)
    (sent1 : C.Party → C.Party → Option (Msg E)) (k : C.Party) :
    (andMids real K R.D cL.1.2 a.1 sent1 k).isSome =
      (andMids real K R.D cR.1.2 b.1 sent1 k).isSome :=
  firstMids_isSome K R.D (andLoc (E := E) real R.D) cL.1.2 cR.1.2 a.1 b.1
    (fun k => ⟨fun e => (hab.1 k).2.1.2 e, fun e => (hab.1 k).2.1.1 e⟩)
    (fun k r hr => by obtain ⟨xa, _, _, hxa, _⟩ := and_stOf real R rel hab hr; simp [hxa])
    (fun k r hr => by
      have ha : a.1 k ≠ none := fun e => by rw [(hab.1 k).2.1.2 e] at hr; cases hr
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
      obtain ⟨_, xb, _, _, hxb, _⟩ := and_stOf real R rel hab hr'
      simp [hxb]) sent1 k

/-- An honest operator that passes the first round in the real run has states, draws and results
of the first round in the two runs. -/
private theorem and_full (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C} {pad : KeyName C → ℕ → Bit}
    {N : ℕ} (hab : DrawsMid R pad (R.label pre) N cL cR a b)
    (sent1 : C.Party → C.Party → Option (Msg E)) {k : C.Party}
    (hm : (andMids real K R.D cL.1.2 a.1 sent1 k).isSome) :
    ∃ xa xb rzL rzR, cL.1.2 k = some xa ∧ cR.1.2 k = some xb ∧ a.1 k = some rzL ∧
      b.1 k = some rzR ∧ k ∉ R.D.1 ∧
      andMids real K R.D cL.1.2 a.1 sent1 k = some (rzL, andInbox1 real K R.D cL.1.2 a.1 sent1 k) ∧
      andMids real K R.D cR.1.2 b.1 sent1 k = some (rzR, andInbox1 real K R.D cR.1.2 b.1 sent1 k) := by
  obtain ⟨mL, hmL⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨mR, hmR⟩ := Option.isSome_iff_exists.1
    ((and_mids_isSome real K R rel hab sent1 k).symm.trans hm)
  obtain ⟨hk, rzL, hrL, _, rfl⟩ := andMids_some hmL
  obtain ⟨_, rzR, hrR, _, rfl⟩ := andMids_some hmR
  obtain ⟨xa, xb, rzR', hxa, hxb, hrR', _⟩ := and_stOf real R rel hab hrL
  rw [hrR] at hrR'
  obtain rfl := Option.some.inj hrR'
  exact ⟨xa, xb, rzL, rzR, hxa, hxb, hrL, hrR, hk, hmL, hmR⟩

/-- With the pads of `and`, the sum at an honest collector of a gate whose filled term the
coalition holds is the same in the two runs. -/
private theorem and_sum_known (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent1 : C.Party → C.Party → Option (Msg E)) {i : C.Party} (hi : i ∉ R.D.1)
    {xa xb : ExecState C P} (ha : cL.1.2 i = some xa) (hb : cR.1.2 i = some xb)
    {rzL rzR : PrssOutput C Bit} (hL : a.1 i = some rzL) (hR : b.1 i = some rzR) {g : ℕ}
    (hgc : g < (layerGates s.circuits s.layers).length) (hκ : (K.collector g).2 = i)
    (hk : KnownTo R.D.1 (K.collector g).1) :
    andSum K xa rzL (andInbox1 real K R.D cL.1.2 a.1 sent1 i) g =
      andSum K xb rzR (andInbox1 real K R.D cR.1.2 b.1 sent1 i) g := by
  have st := rel.andStates real R ha hb
  have hg1 : g ∈ collectedBy K (layerGates s.circuits s.layers).length i :=
    List.mem_filter.2 ⟨List.mem_range.2 hgc, by simp [hκ]⟩
  unfold andSum
  rw [st.selfL, st.selfR, st.countL, st.countR,
    st.andU K R hi ha hb ((hab.1 i).2.2 rzL rzR hL hR) hgc hk]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  by_cases hjD : j ∈ R.D.1
  · rw [andInbox1_corrupt hjD, andInbox1_corrupt hjD]
  · cases hjL : a.1 j with
    | none =>
      have hjR := (hab.1 j).2.1.2 hjL
      simp [andInbox1, roundInbox, hjD, hjL, hjR, firstStep, roundStep, Step.delivered]
    | some rj =>
      obtain ⟨xj, yj, rj', hxj, hyj, hjR, _⟩ := and_stOf real R rel hab hjL
      rw [andInbox1_honest hjD hxj hjL, andInbox1_honest hjD hyj hjR]
      have stj := rel.andStates real R hxj hyj
      unfold andOut1
      rw [stj.selfL, stj.selfR, stj.countL, stj.countR]
      simp only [hji.symm, ne_eq, not_false_eq_true, ite_true]
      rw [bitAt_map_idxOf _ _ hg1, bitAt_map_idxOf _ _ hg1]
      exact stj.andU K R hjD hxj hyj ((hab.1 j).2.2 rj rj' hjL hjR) hgc hk

/-- With the pads of `and`, the new copy of a term that the coalition holds is the same in the two
runs, when all honest operators pass the first round. -/
private theorem andZ_known (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent1 sent2 : C.Party → C.Party → Option (Msg E))
    (full : ∀ k, k ∉ R.D.1 → (andMids real K R.D cL.1.2 a.1 sent1 k).isSome)
    {i : C.Party} (hi : i ∉ R.D.1)
    {xa xb : ExecState C P} (ha : cL.1.2 i = some xa) (hb : cR.1.2 i = some xb)
    {rzL rzR : PrssOutput C Bit} (hL : a.1 i = some rzL) (hR : b.1 i = some rzR)
    {T : C.Term} (hT : KnownTo R.D.1 T) :
    andZ K xa rzL (andInbox1 real K R.D cL.1.2 a.1 sent1 i)
        (andInbox2 real K R.D cL.1.2 a.1 sent1 sent2 i) T =
      andZ K xb rzR (andInbox1 real K R.D cR.1.2 b.1 sent1 i)
        (andInbox2 real K R.D cR.1.2 b.1 sent1 sent2 i) T := by
  have st := rel.andStates real R ha hb
  funext g
  unfold andZ
  rw [st.selfL, st.selfR, st.countL, st.countR]
  by_cases h0 : i ∉ C.holders T ∨ (layerGates s.circuits s.layers).length ≤ g
  · rw [ite_eq_left h0, ite_eq_left h0]
  rw [ite_eq_right h0, ite_eq_right h0]
  have hiT : i ∈ C.holders T := by tauto
  have hgc : g < (layerGates s.circuits s.layers).length := by omega
  by_cases hstar : T = (K.collector g).1
  · rw [ite_eq_left hstar, ite_eq_left hstar]
    have hk : KnownTo R.D.1 (K.collector g).1 := hstar ▸ hT
    by_cases hκ : (K.collector g).2 = i
    · rw [ite_eq_left hκ, ite_eq_left hκ]
      exact and_sum_known real K R rel hab sent1 hi ha hb hL hR hgc hκ hk
    · rw [ite_eq_right hκ, ite_eq_right hκ]
      by_cases hκD : (K.collector g).2 ∈ R.D.1
      · rw [andInbox2_corrupt hκD, andInbox2_corrupt hκD]
      · obtain ⟨xκ, yκ, rκ, rκ', hxκ, hyκ, hrκ, hrκ', _, hmL, hmR⟩ :=
          and_full real K R rel hab sent1 (full _ hκD)
        rw [andInbox2_honest hκD hxκ hmL, andInbox2_honest hκD hyκ hmR]
        have stκ := rel.andStates real R hxκ hyκ
        unfold andOut2
        rw [stκ.selfL, stκ.selfR, stκ.countL, stκ.countR]
        have ne : i ≠ (K.collector g).2 := fun e => hκ e.symm
        simp only [ne, ne_eq, not_false_eq_true, ite_true]
        have hgf : g ∈ forwardedTo K (layerGates s.circuits s.layers).length (K.collector g).2 i :=
          List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_range.2 hgc, by simp⟩,
            by simpa [← hstar] using hiT⟩
        rw [bitAt_map_idxOf _ _ hgf, bitAt_map_idxOf _ _ hgf]
        exact and_sum_known real K R rel hab sent1 hκD hxκ hyκ hrκ hrκ' hgc rfl hk
  · rw [ite_eq_right hstar, ite_eq_right hstar, (hab.1 i).2.2 rzL rzR hL hR |>.1 T g, padTerm_andPad]
    have ne : ¬ (lackedTerm R.D.1 = some T ∧ T ≠ (K.collector g).1) :=
      fun e => lackedTerm_not_known e.1 hT
    simp [ne]

/-- The clause `known` after the two rounds. -/
private theorem andKnownAfter : AndKnownAfter real K P := by
  intro R σ pre s cL cR a b set sent1 sent2 i a' b' ha' hb' T hT
  obtain ⟨_, _, _, rel, hab, _, _⟩ := set
  have full := andNew_full ha'
  obtain ⟨hi, x, m, hx, hm, _, rfl⟩ := andNew_some ha'
  obtain ⟨_, y, m', hy, hm', _, rfl⟩ := andNew_some hb'
  obtain ⟨x', y', rzL, rzR, hx', hy', hrL, hrR, _, hmL, hmR⟩ :=
    and_full real K R rel hab sent1 (full i hi)
  rw [hx] at hx'
  obtain rfl := Option.some.inj hx'
  rw [hy] at hy'
  obtain rfl := Option.some.inj hy'
  rw [hm] at hmL
  obtain rfl := Option.some.inj hmL
  rw [hm'] at hmR
  obtain rfl := Option.some.inj hmR
  have st := rel.andStates real R hx hy
  exact sameAt_andState _ K (st.known T hT) (by rw [st.selfL, st.selfR]) st.gates _ _ _
    (andZ_known real K R rel hab sent1 sent2 full hi hx hy hrL hrR hT)

end Known

section Lacked

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) (D : Coalition C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Honest holders of a hidden term get the same product copy from their collector's sum or from
the cached term stream. -/
theorem andZ_same (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent1 sent2 : C.Party → C.Party → Option (Msg E))
    (seeds : C.Term → Seed) (ρ : ℕ) (cache : (StreamInput C →ₒ Bit).QueryCache)
    (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G)
    (stOf : ∀ k r, rs k = some r → (st k).isSome)
    (full : ∀ k, k ∉ D.1 → (andMids real K D st rs sent1 k).isSome)
    (record : ∀ k rz, rs k = some rz → ∀ T, k ∈ C.holders T → Hidden D (.term T) →
      ∀ g < G.length, cache (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (i j : C.Party) (xi xj : ExecState C P) (rzi rzj : PrssOutput C Bit)
    (hxi : st i = some xi) (hxj : st j = some xj) (hri : rs i = some rzi)
    (hrj : rs j = some rzj) (T : C.Term) (hT : ¬ KnownTo D.1 T) (hiT : i ∈ C.holders T)
    (hjT : j ∈ C.holders T) :
    andZ K xi rzi (andInbox1 real K D st rs sent1 i) (andInbox2 real K D st rs sent1 sent2 i) T =
      andZ K xj rzj (andInbox1 real K D st rs sent1 j)
        (andInbox2 real K D st rs sent1 sent2 j) T := by
  have count : ∀ k x, st k = some x → Mpc.andCount x = G.length := fun k x hx => by
    unfold Mpc.andCount
    rw [(self k x hx).2]
  have live : ∀ k, k ∉ D.1 → ∃ x rz, st k = some x ∧ rs k = some rz ∧
      andMids real K D st rs sent1 k = some (rz, andInbox1 real K D st rs sent1 k) := by
    intro k hk
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (full k hk)
    obtain ⟨_, rz, hr, _, rfl⟩ := andMids_some hm
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (stOf k rz hr)
    exact ⟨x, rz, hx, hr, hm⟩
  funext g
  unfold andZ
  rw [(self i xi hxi).1, count i xi hxi, (self j xj hxj).1, count j xj hxj]
  by_cases hg : G.length ≤ g
  · simp [hg]
  have hiT' : ¬ (i ∉ C.holders T ∨ G.length ≤ g) := by simp [hiT, hg]
  have hjT' : ¬ (j ∉ C.holders T ∨ G.length ≤ g) := by simp [hjT, hg]
  rw [ite_eq_right hiT', ite_eq_right hjT']
  by_cases hstar : T = (K.collector g).1
  · rw [ite_eq_left hstar, ite_eq_left hstar]
    have honest : (K.collector g).2 ∉ D.1 := fun m =>
      hT ⟨(K.collector g).2, m, hstar ▸ K.collector_held g⟩
    obtain ⟨xk, rk, hxk, hrk, hmk⟩ := live _ honest
    have val : ∀ (l : C.Party) (xl : ExecState C P) (rzl : PrssOutput C Bit), st l = some xl →
        rs l = some rzl → l ∈ C.holders T →
        (if (K.collector g).2 = l then andSum K xl rzl (andInbox1 real K D st rs sent1 l) g
          else Msg.bitAt (andInbox2 real K D st rs sent1 sent2 l (K.collector g).2)
            ((forwardedTo K G.length (K.collector g).2 l).idxOf g)) =
          andSum K xk rk (andInbox1 real K D st rs sent1 (K.collector g).2) g := by
      intro l xl rzl hxl hrl hl
      by_cases e : (K.collector g).2 = l
      · rw [ite_eq_left e]
        subst e
        obtain rfl := Option.some.inj (hxk.symm.trans hxl)
        obtain rfl := Option.some.inj (hrk.symm.trans hrl)
        rfl
      · rw [ite_eq_right e, andInbox2_honest honest hxk hmk]
        unfold andOut2
        rw [(self _ xk hxk).1, count _ xk hxk]
        have ne : l ≠ (K.collector g).2 := fun h => e h.symm
        simp only [ne, ne_eq, not_false_eq_true, ite_true]
        have hgf : g ∈ forwardedTo K G.length (K.collector g).2 l :=
          List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_range.2 (by omega), by simp⟩,
            by simpa [← hstar] using hl⟩
        rw [bitAt_map_idxOf _ _ hgf]
    rw [val i xi rzi hxi hri hiT, val j xj rzj hxj hrj hjT]
  · rw [ite_eq_right hstar, ite_eq_right hstar]
    have e1 := record i rzi hri T hiT hT g (by omega)
    have e2 := record j rzj hrj T hjT hT g (by omega)
    rw [e1] at e2
    exact Option.some.inj e2

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In one run, the holders of a term that the coalition lacks have the same copies after `and`. -/
private theorem andNew_lacked (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent1 sent2 : C.Party → C.Party → Option (Msg E))
    (seeds : C.Term → Seed) (ρ : ℕ) (cache : (StreamInput C →ₒ Bit).QueryCache)
    (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G)
    (stOf : ∀ k r, rs k = some r → (st k).isSome)
    (record : ∀ k rz, rs k = some rz → ∀ T, k ∈ C.holders T → Hidden D (.term T) →
      ∀ g < G.length, cache (cell (.term T) (seeds T) ρ g) = some (rz.1 T g))
    (old : ∀ i j a b, st i = some a → st j = some b → ∀ T, ¬ KnownTo D.1 T →
      i ∈ C.holders T → j ∈ C.holders T → SameAt T a b) :
    ∀ i j a' b', andNew real K D st rs sent1 sent2 i = some a' →
      andNew real K D st rs sent1 sent2 j = some b' → ∀ T, ¬ KnownTo D.1 T →
      i ∈ C.holders T → j ∈ C.holders T → SameAt T a' b' := by
  intro i j a' b' ha' hb' T hT hiT hjT
  have full := andNew_full ha'
  obtain ⟨_, x, m, hx, hm, _, rfl⟩ := andNew_some ha'
  obtain ⟨_, x', m', hx', hm', _, rfl⟩ := andNew_some hb'
  obtain ⟨_, rz, hr, _, rfl⟩ := andMids_some hm
  obtain ⟨_, rz', hr', _, rfl⟩ := andMids_some hm'
  refine sameAt_andState _ K (old i j x x' hx hx' T hT hiT hjT)
    (by rw [(self i x hx).1, (self j x' hx').1]; exact ⟨fun _ => hjT, fun _ => hiT⟩)
    (by rw [(self i x hx).2, (self j x' hx').2]) _ _ _ ?_
  exact andZ_same real K D st rs sent1 sent2 seeds ρ cache G self stOf full record i j x x' rz rz'
    hx hx' hr hr' T hT hiT hjT

/-- The clauses `lackedL` and `lackedR` after the two rounds. -/
private theorem andLackedAfter : AndLackedAfter real K P := by
  intro R σ pre s cL cR a b set sent1 sent2
  obtain ⟨_, _, _, rel, hab, recL, recR⟩ := set
  refine ⟨andNew_lacked real K R.D cL.1.2 a.1 sent1 sent2 R.dealing.seed (R.label pre) a.2.2
      (layerGates s.circuits s.layers)
      (fun k x hx => ⟨by rw [(rel.scheduleL k x hx).1]; rfl, (rel.scheduleL k x hx).andGates⟩)
      (fun k r hr => by obtain ⟨xa, _, _, hxa, _⟩ := and_stOf real R rel hab hr; simp [hxa])
      recL rel.lackedL,
    andNew_lacked real K R.D cR.1.2 b.1 sent1 sent2 R.emuSeeds (R.label pre) b.2.2
      (layerGates s.circuits s.layers)
      (fun k x hx => ⟨by rw [(rel.scheduleR k x hx).1]; rfl, (rel.scheduleR k x hx).andGates⟩)
      (fun k r hr => by
        have ha : a.1 k ≠ none := fun e => by rw [(hab.1 k).2.1.2 e] at hr; cases hr
        obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
        obtain ⟨_, xb, _, _, hxb, _⟩ := and_stOf real R rel hab hr'
        simp [hxb])
      recR rel.lackedR⟩

end Lacked

section Recorded

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) (D : Coalition C)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In one run, two holders of a term with equal views have the same copies after `and`. -/
private theorem andNew_recorded (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent1 sent2 : C.Party → C.Party → Option (Msg E))
    (G : List (ℕ × Affine × Affine)) (h : RecordedCopies st)
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G)
    (lengths : ∀ i j a b, st i = some a → st j = some b → ∀ T, i ∈ C.holders T →
      j ∈ C.holders T → (a.run.history T).length = (b.run.history T).length)
    (agree : HoldersAgree G.length rs) :
    RecordedCopies (andNew real K D st rs sent1 sent2) :=
  recordedCopies_and (hiddenHash real D) K .collector h (fun k x hx => (self k x hx).1) lengths
    (fun i j x y hx hy => (self i x hx).2.trans (self j y hy).2.symm)
    (fun i j a' b' ha' hb' => by
      obtain ⟨_, x, m, hx, hm, _, rfl⟩ := andNew_some ha'
      obtain ⟨_, y, m', hy, hm', _, rfl⟩ := andNew_some hb'
      obtain ⟨_, rz, hr, _, rfl⟩ := andMids_some hm
      obtain ⟨_, rz', hr', _, rfl⟩ := andMids_some hm'
      have cx : Mpc.andCount x = G.length := by
        unfold Mpc.andCount
        rw [(self i x hx).2]
      have cy : Mpc.andCount y = G.length := by
        unfold Mpc.andCount
        rw [(self j y hy).2]
      refine ⟨x, y, _, _, hx, hy, rfl, rfl, fun T hiT hjT g hg => ?_⟩
      exact andZ_unrecorded K _ _ _ _ (by rw [(self i x hx).1]; exact hiT)
        (by rw [(self j y hy).1]; exact hjT) (cx.trans cy.symm)
        (fun g hg => agree i j rz rz' hr hr' T hiT hjT g (cx ▸ hg)) g hg)

/-- The clauses `recordedL` and `recordedR` after the two rounds. -/
private theorem andRecordedAfter : AndRecordedAfter real K P := by
  intro R σ pre s cL cR a b set agreeL agreeR sent1 sent2
  obtain ⟨_, _, _, rel, _, _, _⟩ := set
  obtain ⟨_, _, lenL, lenR⟩ := rel.views
  exact ⟨andNew_recorded real K R.D cL.1.2 a.1 sent1 sent2 (layerGates s.circuits s.layers)
      rel.recordedL
      (fun k x hx => ⟨by rw [(rel.scheduleL k x hx).1]; rfl, (rel.scheduleL k x hx).andGates⟩)
      (fun i j x y hx hy T hi hj => by rw [lenL i x hx T hi, lenL j y hy T hj]) agreeL,
    andNew_recorded real K R.D cR.1.2 b.1 sent1 sent2 (layerGates s.circuits s.layers)
      rel.recordedR
      (fun k x hx => ⟨by rw [(rel.scheduleR k x hx).1]; rfl, (rel.scheduleR k x hx).andGates⟩)
      (fun i j x y hx hy T hi hj => by rw [lenR i x hx T hi, lenR j y hy T hj]) agreeR⟩

end Recorded

section Split

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The copies of the wires of a term before `and` are equal when the copies after it are. -/
private theorem andState_blocks_inj {T : C.Term} {x y : ExecState C P} {zx zy : Shares C Bit}
    {mode : ReshareMode} (gates : andGates x = andGates y)
    (h : (andState hash K mode x zx).blocks.map (· T) =
      (andState hash K mode y zy).blocks.map (· T)) :
    x.blocks.map (· T) = y.blocks.map (· T) := by
  change (x.blocks.zipIdx.map fun p (T' : C.Term) => p.1 T' ++
        (((andGates x).zipIdx.filter (·.1.1 = p.2)).map fun q => zx T' q.2)).map (· T) =
      (y.blocks.zipIdx.map fun p (T' : C.Term) => p.1 T' ++
        (((andGates y).zipIdx.filter (·.1.1 = p.2)).map fun q => zy T' q.2)).map (· T) at h
  rw [List.map_map, List.map_map] at h
  have e := zipIdx_map_proj x.blocks (· T) fun v k =>
    v ++ (((andGates x).zipIdx.filter (·.1.1 = k)).map fun q => zx T q.2)
  have e' := zipIdx_map_proj y.blocks (· T) fun v k =>
    v ++ (((andGates y).zipIdx.filter (·.1.1 = k)).map fun q => zy T q.2)
  have h2 := e.symm.trans (h.trans e')
  have len : (x.blocks.map (· T)).length = (y.blocks.map (· T)).length := by
    have := congrArg List.length h2
    simpa using this
  refine List.ext_getElem len fun k h1 h1' => ?_
  have := congrArg (·[k]?) h2
  simp only [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h1', Option.map_some, Option.some.injEq] at this
  refine (List.append_inj' this ?_).1
  simp [gates]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The copies before `and` are the same when the copies after it are the same. -/
theorem SameAt.of_and {T : C.Term} {x y : ExecState C P} {zx zy : Shares C Bit}
    {mode : ReshareMode}
    (h : SameAt T (andState hash K mode x zx) (andState hash K mode y zy))
    (hx : x.ctx.self ∈ C.holders T) (hy : y.ctx.self ∈ C.holders T)
    (len : x.tuples.length = y.tuples.length) (gates : andGates x = andGates y) :
    SameAt T x y := by
  have count : Mpc.andCount x = Mpc.andCount y := by
    unfold Mpc.andCount
    rw [gates]
  obtain ⟨h1, h2, h3, h4⟩ := h
  change List.Forall₂ _
    (x.tuples ++ [(⟨andX K x, andY K x, zx, Mpc.andCount x, mode⟩ : Tuple C)])
    (y.tuples ++ [(⟨andX K y, andY K y, zy, Mpc.andCount y, mode⟩ : Tuple C)]) at h2
  have take := List.forall₂_take x.tuples.length h2
  rw [List.take_left' rfl, List.take_left' len.symm] at take
  refine ⟨andState_blocks_inj hash K gates h1, take, h3, ?_⟩
  change (if x.ctx.self ∈ C.holders T then _ else _) =
    (if y.ctx.self ∈ C.holders T then _ else _) at h4
  rw [ite_eq_left hx, ite_eq_left hy] at h4
  refine (List.append_inj' h4 ?_).1
  rw [length_flatMap_toBits, length_flatMap_toBits, count]

end Split

section Algebra

variable [Field E] [Algebra Bit E] (K : Constants C E) (D : Coalition C)
  (stL stR : C.Party → Option (ExecState C P))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- With the pads of `and`, the value `u_i` of an honest operator at a gate whose filled term is
the first lacked term differs in the two runs by the difference of its products. -/
private theorem andU_add_star (i : C.Party) (hi : i ∉ D.1) (a b : ExecState C P) (ha : stL i = some a)
    (hb : stR i = some b) (sa : a.ctx.self = i) (sb : b.ctx.self = i) (count : ℕ)
    (rzL rzR : PrssOutput C Bit) (rel : DrawRel D (andPad K D stL stR) count i rzL rzR)
    (g : ℕ) (hg : g < count) (hstar : lackedTerm D.1 = some (K.collector g).1) :
    andU K a rzL g = andU K b rzR g + dvOf K stL stR i g := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  have hdv : dvOf K stL stR i g = andV K a g + andV K b g := by simp [dvOf, ha, hb]
  have hE : andPadE K D stL stR i g = 0 := by simp [andPadE, hstar]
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
        rzR.1 T g := by
    refine Finset.sum_congr rfl fun T hT => ?_
    obtain ⟨ne, own⟩ := (Finset.mem_filter.1 hT).2
    have held : i ∈ C.holders T := own ▸ K.owner_held T
    rw [rel.1 T g, padTerm_andPad K D stL stR i count g T]
    have no : ¬ (lackedTerm D.1 = some T ∧ T ≠ (K.collector g).1) := fun h => by
      rw [hstar] at h
      exact ne (Option.some.inj h.1).symm
    simp [held, hg, no]
  unfold andU
  rw [sa, sb, hB, hC, hE, hdv]
  linear_combination -(two (andV K b g))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The sum over all pairs of terms is the sum over the operators of their pairs. -/
theorem sum_pairs (f : C.Term × C.Term → Bit) :
    ∑ AB, f AB = ∑ i, ∑ AB ∈ K.pairs i, f AB := by
  symm
  calc ∑ i, ∑ AB ∈ K.pairs i, f AB = ∑ i, ∑ AB, if AB ∈ K.pairs i then f AB else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ AB, ∑ i, if AB ∈ K.pairs i then f AB else 0 := Finset.sum_comm
    _ = ∑ AB, f AB := Finset.sum_congr rfl fun AB _ => by
        obtain ⟨i0, h0, hu⟩ := K.pairs_unique AB
        rw [Finset.sum_eq_single i0 (fun j _ hj => ite_eq_right fun hm => hj (hu j hm)) (by simp),
          ite_eq_left h0]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The left operand share vanishes beyond the gate count. -/
theorem andX_ge {x : ExecState C P} {g : ℕ} (hg : Mpc.andCount x ≤ g) (T : C.Term) :
    andX K x T g = 0 := by
  unfold andX operandShares
  rw [List.getElem?_eq_none (by simpa [Mpc.andCount] using hg)]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The local contribution to the product vanishes beyond the gate count. -/
theorem andV_ge {x : ExecState C P} {g : ℕ} (hg : Mpc.andCount x ≤ g) :
    andV K x g = 0 := by
  unfold andV mulRep
  exact Finset.sum_eq_zero fun AB _ => by rw [andX_ge K hg, zero_mul]

end Algebra

section Deviations

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- Executing an AND layer preserves the existing tuples. -/
theorem andState_tuples_lt (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    {x : ExecState C P} {mode : ReshareMode} {z : Shares C Bit} {k : ℕ}
    (hk : k < x.tuples.length) : (andState hash K mode x z).tuples[k]? = x.tuples[k]? :=
  List.getElem?_append_left hk

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The appended tuple records the operands, product sharing, gate count and reshare mode of the
layer. -/
theorem andState_tuples_at (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    {x : ExecState C P} {mode : ReshareMode} {z : Shares C Bit} {n : ℕ}
    (h : x.tuples.length = n) : (andState hash K mode x z).tuples[n]? =
      some ⟨andX K x, andY K x, z, Mpc.andCount x, mode⟩ := by
  subst h
  simp [andState]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- There is no tuple past the appended AND tuple. -/
theorem andState_tuples_gt (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    {x : ExecState C P} {mode : ReshareMode} {z : Shares C Bit} {k : ℕ}
    (hk : x.tuples.length < k) : (andState hash K mode x z).tuples[k]? = none := by
  apply List.getElem?_eq_none
  simp [andState]
  omega

/-- The same honest operators have a state after the two rounds. -/
private theorem and_live (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C} {pad : KeyName C → ℕ → Bit}
    {N : ℕ} (hab : DrawsMid R pad (R.label pre) N cL cR a b)
    (sent1 sent2 : C.Party → C.Party → Option (Msg E)) (j : C.Party) :
    (andNew real K R.D cL.1.2 a.1 sent1 sent2 j).isSome =
      (andNew real K R.D cR.1.2 b.1 sent1 sent2 j).isSome := by
  have midL : ∀ k m, andMids real K R.D cL.1.2 a.1 sent1 k = some m → (cL.1.2 k).isSome := by
    intro k m hm
    obtain ⟨_, rz, hr, _⟩ := andMids_some hm
    obtain ⟨xa, _, _, hxa, _⟩ := and_stOf real R rel hab hr
    simp [hxa]
  have midR : ∀ k m, andMids real K R.D cR.1.2 b.1 sent1 k = some m → (cR.1.2 k).isSome := by
    intro k m hm
    obtain ⟨_, rz, hr, _⟩ := andMids_some hm
    have ha : a.1 k ≠ none := fun e => by rw [(hab.1 k).2.1.2 e] at hr; cases hr
    obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 ha
    obtain ⟨_, xb, _, _, hxb, _⟩ := and_stOf real R rel hab hr'
    simp [hxb]
  have mids := and_mids_isSome real K R rel hab sent1
  have test : ∀ j, (C.parties.any fun k =>
        Msg.isAbort (andInbox2 real K R.D cL.1.2 a.1 sent1 sent2 j k)) =
      (C.parties.any fun k => Msg.isAbort (andInbox2 real K R.D cR.1.2 b.1 sent1 sent2 j k)) := by
    intro j
    congr 1
    funext k
    by_cases hk : k ∈ R.D.1
    · rw [andInbox2_corrupt hk, andInbox2_corrupt hk]
    · rw [andInbox2_isAbort midL j hk, andInbox2_isAbort midR j hk]
      have e := mids k
      revert e
      cases andMids real K R.D cL.1.2 a.1 sent1 k <;>
        cases andMids real K R.D cR.1.2 b.1 sent1 k <;> simp
  cases hL : andNew real K R.D cL.1.2 a.1 sent1 sent2 j with
  | none =>
    cases hR : andNew real K R.D cR.1.2 b.1 sent1 sent2 j with
    | none => rfl
    | some b' =>
      obtain ⟨hj, y, m', hy, hm', ab, _⟩ := andNew_some hR
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 ((mids j).trans (by rw [hm']; rfl))
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (midL j m hm)
      rw [andNew_of hj hx hm ((test j).trans ab)] at hL
      cases hL
  | some a' =>
    obtain ⟨hj, x, m, hx, hm, ab, _⟩ := andNew_some hL
    obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.1 ((mids j).symm.trans (by rw [hm]; rfl))
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (midR j m' hm')
    rw [andNew_of hj hy hm' ((test j).symm.trans ab)]
    rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In one run, a holder of the filled term of a gate with an honest collector gets the sum at
the collector. -/
private theorem andZ_star (D : Coalition C) (st : C.Party → Option (ExecState C P))
    (rs : C.Party → Option (PrssOutput C Bit)) (sent1 sent2 : C.Party → C.Party → Option (Msg E))
    (G : List (ℕ × Affine × Affine))
    (self : ∀ k x, st k = some x → x.ctx.self = k ∧ andGates x = G) {g : ℕ} (hg : g < G.length)
    (honest : (K.collector g).2 ∉ D.1) {xk : ExecState C P} {rk : PrssOutput C Bit}
    (hxk : st (K.collector g).2 = some xk) (hrk : rs (K.collector g).2 = some rk)
    (hmk : andMids real K D st rs sent1 (K.collector g).2 =
      some (rk, andInbox1 real K D st rs sent1 (K.collector g).2))
    {l : C.Party} {xl : ExecState C P} {rl : PrssOutput C Bit} (hxl : st l = some xl)
    (hrl : rs l = some rl) (hl : l ∈ C.holders (K.collector g).1) :
    andZ K xl rl (andInbox1 real K D st rs sent1 l) (andInbox2 real K D st rs sent1 sent2 l)
      (K.collector g).1 g = andSum K xk rk (andInbox1 real K D st rs sent1 (K.collector g).2) g := by
  have count : ∀ k x, st k = some x → Mpc.andCount x = G.length := fun k x hx => by
    unfold Mpc.andCount
    rw [(self k x hx).2]
  unfold andZ
  rw [(self l xl hxl).1, count l xl hxl]
  have hl' : ¬ (l ∉ C.holders (K.collector g).1 ∨ G.length ≤ g) := by simp [hl, hg]
  rw [ite_eq_right hl', ite_eq_left rfl]
  by_cases e : (K.collector g).2 = l
  · rw [ite_eq_left e]
    subst e
    obtain rfl := Option.some.inj (hxk.symm.trans hxl)
    obtain rfl := Option.some.inj (hrk.symm.trans hrl)
    rfl
  · rw [ite_eq_right e, andInbox2_honest honest hxk hmk]
    unfold andOut2
    rw [(self _ xk hxk).1, count _ xk hxk]
    have ne : l ≠ (K.collector g).2 := fun h => e h.symm
    simp only [ne, ne_eq, not_false_eq_true, ite_true]
    have hgf : g ∈ forwardedTo K G.length (K.collector g).2 l :=
      List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_range.2 hg, by simp⟩, by simpa using hl⟩
    rw [bitAt_map_idxOf _ _ hgf]

/-- With the pads of `and`, the value `u_j` of an honest operator at a gate whose filled term the
coalition lacks differs in the two runs by its product difference when the filled term is the
first lacked term, and is the same else. -/
private theorem and_u_delta (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    {j : C.Party} (hj : j ∉ R.D.1) {xa xb : ExecState C P} (ha : cL.1.2 j = some xa)
    (hb : cR.1.2 j = some xb) {rzL rzR : PrssOutput C Bit} (hL : a.1 j = some rzL)
    (hR : b.1 j = some rzR) {g : ℕ} (hgc : g < (layerGates s.circuits s.layers).length)
    (hT : ¬ KnownTo R.D.1 (K.collector g).1) :
    andU K xa rzL g = andU K xb rzR g +
      if j ∉ R.D.1 ∧ lackedTerm R.D.1 = some (K.collector g).1 then dvOf K cL.1.2 cR.1.2 j g
      else 0 := by
  have st := rel.andStates real R ha hb
  by_cases hl : lackedTerm R.D.1 = some (K.collector g).1
  · rw [ite_eq_left ⟨hj, hl⟩]
    exact andU_add_star K R.D cL.1.2 cR.1.2 j hj xa xb ha hb st.selfL st.selfR _ rzL rzR
      ((hab.1 j).2.2 rzL rzR hL hR) g hgc hl
  · rw [ite_eq_right (fun h => hl h.2), add_zero]
    exact andU_add K R.D cL.1.2 cR.1.2 j hj xa xb ha hb st.selfL st.selfR _ rzL rzR
      ((hab.1 j).2.2 rzL rzR hL hR) g hgc hl (fun hn => absurd (known_of_none hn _) hT)

/-- With the pads of `and`, the sum at an honest collector of a gate whose filled term the
coalition lacks differs in the two runs by the sum of the differences of the values `u_j`. -/
private theorem and_sum_delta (R : Run C P) {σ : Type} {pre : Program P} {s : Sym}
    {cL cR : Cut C P (World hs C) σ} (rel : Related real R pre s cL cR)
    {a b : (C.Party → Option (PrssOutput C Bit)) × World hs C}
    (hab : DrawsMid R (andPad K R.D cL.1.2 cR.1.2) (R.label pre)
      (layerGates s.circuits s.layers).length cL cR a b)
    (sent1 : C.Party → C.Party → Option (Msg E))
    (full : ∀ k, k ∉ R.D.1 → (andMids real K R.D cL.1.2 a.1 sent1 k).isSome)
    {i : C.Party} (hi : i ∉ R.D.1)
    {xa xb : ExecState C P} (ha : cL.1.2 i = some xa) (hb : cR.1.2 i = some xb)
    {rzL rzR : PrssOutput C Bit} (hL : a.1 i = some rzL) (hR : b.1 i = some rzR) {g : ℕ}
    (hgc : g < (layerGates s.circuits s.layers).length) (hκ : (K.collector g).2 = i)
    (hT : ¬ KnownTo R.D.1 (K.collector g).1) :
    andSum K xa rzL (andInbox1 real K R.D cL.1.2 a.1 sent1 i) g =
      andSum K xb rzR (andInbox1 real K R.D cR.1.2 b.1 sent1 i) g +
        ∑ j, if j ∉ R.D.1 ∧ lackedTerm R.D.1 = some (K.collector g).1 then
          dvOf K cL.1.2 cR.1.2 j g else 0 := by
  have st := rel.andStates real R ha hb
  have hg1 : g ∈ collectedBy K (layerGates s.circuits s.layers).length i :=
    List.mem_filter.2 ⟨List.mem_range.2 hgc, by simp [hκ]⟩
  unfold andSum
  rw [st.selfL, st.selfR, st.countL, st.countR,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    and_u_delta real K R rel hab hi ha hb hL hR hgc hT]
  have rest : ∑ j ∈ Finset.univ.erase i,
      Msg.bitAt (andInbox1 real K R.D cL.1.2 a.1 sent1 i j)
        ((collectedBy K (layerGates s.circuits s.layers).length i).idxOf g) =
      ∑ j ∈ Finset.univ.erase i,
        Msg.bitAt (andInbox1 real K R.D cR.1.2 b.1 sent1 i j)
          ((collectedBy K (layerGates s.circuits s.layers).length i).idxOf g) +
      ∑ j ∈ Finset.univ.erase i,
        (if j ∉ R.D.1 ∧ lackedTerm R.D.1 = some (K.collector g).1 then
          dvOf K cL.1.2 cR.1.2 j g else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    by_cases hjD : j ∈ R.D.1
    · rw [andInbox1_corrupt hjD, andInbox1_corrupt hjD, ite_eq_right (fun h => h.1 hjD), add_zero]
    · obtain ⟨xj, yj, rj, rj', hxj, hyj, hjL, hjR, _, _, _⟩ :=
        and_full real K R rel hab sent1 (full j hjD)
      rw [andInbox1_honest hjD hxj hjL, andInbox1_honest hjD hyj hjR]
      have stj := rel.andStates real R hxj hyj
      unfold andOut1
      rw [stj.selfL, stj.selfR, stj.countL, stj.countR]
      simp only [hji.symm, ne_eq, not_false_eq_true, ite_true]
      rw [bitAt_map_idxOf _ _ hg1, bitAt_map_idxOf _ _ hg1]
      exact and_u_delta real K R rel hab hjD hxj hyj hjL hjR hgc hT
  rw [rest]
  ring

end Deviations

section DeviationsClause

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The clause `deviations` after the two rounds. -/
private theorem andDeviationsAfter : AndDeviationsAfter real K P := by
  intro R σ pre s cL cR a b set sent1 sent2 hlive hns k g
  obtain ⟨_, _, _, rel, hab, _, _⟩ := set
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  obtain ⟨i₀, hi₀⟩ := exists_honest R.D
  obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.1 (hlive i₀ hi₀)
  have full := andNew_full ha₀
  have liveR : AllLive R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2) := fun i hi =>
    (and_live real K R rel hab sent1 sent2 i) ▸ hlive i hi
  have liveL0 : AllLive R.D cL.1.2 := fun j hj => by
    obtain ⟨x, _, _, _, hx, _⟩ := and_full real K R rel hab sent1 (full j hj)
    simp [hx]
  have liveR0 : AllLive R.D cR.1.2 := fun j hj => by
    obtain ⟨_, y, _, _, _, hy, _⟩ := and_full real K R rel hab sent1 (full j hj)
    simp [hy]
  have newL : ∀ j a', andNew real K R.D cL.1.2 a.1 sent1 sent2 j = some a' → ∃ x rz,
      cL.1.2 j = some x ∧ a.1 j = some rz ∧
      a' = andState (hiddenHash real R.D) K .collector x (andZ K x rz
        (andInbox1 real K R.D cL.1.2 a.1 sent1 j) (andInbox2 real K R.D cL.1.2 a.1 sent1 sent2 j)) := by
    intro j a' h
    obtain ⟨_, x, m, hx, hm, _, rfl⟩ := andNew_some h
    obtain ⟨_, rz, hr, _, rfl⟩ := andMids_some hm
    exact ⟨x, rz, hx, hr, rfl⟩
  have newR : ∀ j b', andNew real K R.D cR.1.2 b.1 sent1 sent2 j = some b' → ∃ y rz,
      cR.1.2 j = some y ∧ b.1 j = some rz ∧
      b' = andState (hiddenHash real R.D) K .collector y (andZ K y rz
        (andInbox1 real K R.D cR.1.2 b.1 sent1 j) (andInbox2 real K R.D cR.1.2 b.1 sent1 sent2 j)) := by
    intro j b' h
    obtain ⟨_, y, m, hy, hm, _, rfl⟩ := andNew_some h
    obtain ⟨_, rz, hr, _, rfl⟩ := andMids_some hm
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
        total R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2)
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
        total R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2)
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
    have tupL : ∀ i a' x, andNew real K R.D cL.1.2 a.1 sent1 sent2 i = some a' →
        cL.1.2 i = some x → ∃ rz, a.1 i = some rz ∧ a'.tuples[s.tupleCounts.length]? =
          some ⟨andX K x, andY K x, andZ K x rz (andInbox1 real K R.D cL.1.2 a.1 sent1 i)
            (andInbox2 real K R.D cL.1.2 a.1 sent1 sent2 i), Mpc.andCount x, .collector⟩ := by
      intro i a' x ha' hx
      obtain ⟨x', rz, hx', hr, rfl⟩ := newL i a' ha'
      rw [hx] at hx'
      obtain rfl := Option.some.inj hx'
      exact ⟨rz, hr, andState_tuples_at K _ (lenL i _ hx)⟩
    have tupR : ∀ i b' y, andNew real K R.D cR.1.2 b.1 sent1 sent2 i = some b' →
        cR.1.2 i = some y → ∃ rz, b.1 i = some rz ∧ b'.tuples[s.tupleCounts.length]? =
          some ⟨andX K y, andY K y, andZ K y rz (andInbox1 real K R.D cR.1.2 b.1 sent1 i)
            (andInbox2 real K R.D cR.1.2 b.1 sent1 sent2 i), Mpc.andCount y, .collector⟩ := by
      intro i b' y hb' hy
      obtain ⟨y', rz, hy', hr, rfl⟩ := newR i b' hb'
      rw [hy] at hy'
      obtain rfl := Option.some.inj hy'
      exact ⟨rz, hr, andState_tuples_at K _ (lenR i _ hy)⟩
    have eXL : total R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0) =
        total R.D cL.1.2 (fun x T => andX K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0)
        (fun x T => andX K x T g) (fun _ => 0) hlive liveL0 (fun i _ T _ a' x ha' hx => by
          obtain ⟨rz, _, e⟩ := tupL i a' x ha' hx
          rw [e]
          simp)
      simpa using this
    have eYL : total R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.y T g)).getD 0) =
        total R.D cL.1.2 (fun x T => andY K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.y T g)).getD 0)
        (fun x T => andY K x T g) (fun _ => 0) hlive liveL0 (fun i _ T _ a' x ha' hx => by
          obtain ⟨rz, _, e⟩ := tupL i a' x ha' hx
          rw [e]
          simp)
      simpa using this
    have eXR : total R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2)
        (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0) =
        total R.D cR.1.2 (fun x T => andX K x T g) := by
      have := total_add R.D _ _ (fun a T => ((a.tuples[s.tupleCounts.length]?).map (·.x T g)).getD 0)
        (fun x T => andX K x T g) (fun _ => 0) liveR liveR0 (fun i _ T _ b' y hb' hy => by
          obtain ⟨rz, _, e⟩ := tupR i b' y hb' hy
          rw [e]
          simp)
      simpa using this
    have eYR : total R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2)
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
    have eZ := total_add R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2)
      (andNew real K R.D cR.1.2 b.1 sent1 sent2)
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
        have st := rel.andStates real R hx hy
        by_cases hg : g < (layerGates s.circuits s.layers).length
        · by_cases hT : KnownTo R.D.1 T
          · rw [andZ_known real K R rel hab sent1 sent2 full hi hx hy hrL hrR hT]
            have ne : lackedTerm R.D.1 ≠ some T := fun e => lackedTerm_not_known e hT
            simp [ne]
          · by_cases hstar : T = (K.collector g).1
            · rw [hstar] at hT hiT ⊢
              have honest : (K.collector g).2 ∉ R.D.1 := fun m => hT ⟨_, m, K.collector_held g⟩
              obtain ⟨xκ, yκ, rκ, rκ', hxκ, hyκ, hrκ, hrκ', _, hmL, hmR⟩ :=
                and_full real K R rel hab sent1 (full _ honest)
              rw [andZ_star real K R.D cL.1.2 a.1 sent1 sent2 _ selfGatesL hg honest hxκ hrκ hmL
                  hx hrL hiT,
                andZ_star real K R.D cR.1.2 b.1 sent1 sent2 _ selfGatesR hg honest hyκ hrκ' hmR
                  hy hrR hiT,
                and_sum_delta real K R rel hab sent1 full honest hxκ hyκ hrκ hrκ' hg rfl hT]
              congr 1
              by_cases hl : lackedTerm R.D.1 = some (K.collector g).1
              · simp only [hl, and_true, ite_true]
                rw [dvSum, Finset.sum_filter]
              · simp [hl]
            · unfold andZ
              rw [st.selfL, st.selfR, st.countL, st.countR]
              have h0 : ¬ (i ∉ C.holders T ∨ (layerGates s.circuits s.layers).length ≤ g) := by
                simp [hiT, hg]
              rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right hstar, ite_eq_right hstar,
                ((hab.1 i).2.2 rzL rzR hrL hrR).1 T g, padTerm_andPad]
              simp [hiT, hg, hstar]
        · unfold andZ
          rw [st.countL, st.countR]
          have h0 : (layerGates s.circuits s.layers).length ≤ g := by omega
          simp [h0, dvGe h0])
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
        total R.D (andNew real K R.D cL.1.2 a.1 sent1 sent2)
          (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) =
        total R.D (andNew real K R.D cR.1.2 b.1 sent1 sent2)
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

section CorrectRun

variable [Field E] [Algebra Bit E] (hash : Hash C (OracleComp (unifSpec + StreamWorld hs C)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem zipIdx_filter_fst (G : List (ℕ × Affine × Affine)) (k : ℕ) :
    (G.zipIdx.filter (·.1.1 = k)).map Prod.fst = G.filter (·.1 = k) := by
  have := List.filter_map (f := Prod.fst) (p := fun g : ℕ × Affine × Affine => decide (g.1 = k))
    (l := G.zipIdx)
  rw [List.zipIdx_map_fst] at this
  rw [this]
  rfl

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem andState_blocks_get {x : ExecState C P} {mode : ReshareMode} {z : Shares C Bit} {k : ℕ}
    (hk : k < x.blocks.length) :
    (andState hash K mode x z).blocks[k]? = some fun T => (x.blocks.getD k fun _ => []) T ++
      (((andGates x).zipIdx.filter (·.1.1 = k)).map fun q => z T q.2) := by
  simp [andState, List.getD_eq_getElem?_getD, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem andState_blocks_length {x : ExecState C P} {mode : ReshareMode} {z : Shares C Bit} :
    (andState hash K mode x z).blocks.length = x.blocks.length := by
  simp [andState]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem layerEval_get (G : List (ℕ × Affine × Affine)) (wires : List (List Bit)) {k : ℕ}
    (hk : k < wires.length) :
    (layerEval G wires).getD k [] = wires.getD k [] ++ (G.filter (·.1 = k)).map fun g =>
      g.2.1.eval (wires.getD k []) * g.2.2.eval (wires.getD k []) := by
  simp [layerEval, List.getD_eq_getElem?_getD, hk]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem layerEval_length (G : List (ℕ × Affine × Affine)) (wires : List (List Bit)) :
    (layerEval G wires).length = wires.length := by
  simp [layerEval]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem total_zero_of {D : Coalition C} {st : C.Party → Option (ExecState C P)}
    {f : ExecState C P → C.Term → Bit}
    (h : ∀ T a, (supplier D T).bind st = some a → f a T = 0) : total D st f = 0 := by
  unfold total
  refine Finset.sum_eq_zero fun T _ => ?_
  cases e : (supplier D T).bind st with
  | none => rfl
  | some a => simp [h T a e]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
private theorem blocks_cell (a : ExecState C P) (k : ℕ) (T : C.Term) (w : ℕ) :
    ((a.blocks[k]?).map fun b => (b T).getD w 0).getD 0 =
      ((a.blocks.getD k fun _ => []) T).getD w 0 := by
  cases h : a.blocks[k]? <;> simp [List.getD_eq_getElem?_getD, h]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A clean cut after `and` comes from a clean cut before it. -/
theorem andNew_clean (D : Coalition C) (st st' : C.Party → Option (ExecState C P)) (n₀ : ℕ)
    {mode : ReshareMode}
    (new : ∀ j a', st' j = some a' → ∃ x z, st j = some x ∧ a' = andState hash K mode x z)
    (old : ∀ j x, st j = some x → x.ctx.self = j ∧ x.tuples.length = n₀)
    (gates : ∀ i j x y, st i = some x → st j = some y → andGates x = andGates y)
    (corrupt : ∀ i ∈ D.1, st i = none) (cl : Clean D st') : Clean D st := by
  have live : AllLive D st := fun i hi => by
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (cl.1 i hi)
    obtain ⟨x, _, hx, _⟩ := new i a' ha'
    simp [hx]
  have back : ∀ i x, st i = some x → ∃ z, st' i = some (andState hash K mode x z) := by
    intro i x hx
    have hi : i ∉ D.1 := fun m => by rw [corrupt i m] at hx; cases hx
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (cl.1 i hi)
    obtain ⟨x', z, hx', e⟩ := new i a' ha'
    rw [hx] at hx'
    rw [← Option.some.inj hx'] at e
    exact ⟨z, e ▸ ha'⟩
  refine ⟨live, supplied_of_live live, fun i j x y hx hy T hiT hjT => ?_, fun k g => ?_⟩
  · obtain ⟨zx, hx'⟩ := back i x hx
    obtain ⟨zy, hy'⟩ := back j y hy
    exact SameAt.of_and hash K (cl.2.2.1 i j _ _ hx' hy' T hiT hjT)
      (by rw [(old i x hx).1]; exact hiT) (by rw [(old j y hy).1]; exact hjT)
      (by rw [(old i x hx).2, (old j y hy).2]) (gates i j x y hx hy)
  · by_cases hk : k < n₀
    · have step : ∀ f : Tuple C → C.Term → Bit,
          total D st' (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) =
          total D st (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) := fun f => by
        have := total_add D st' st (fun a T => ((a.tuples[k]?).map (f · T)).getD 0)
          (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) (fun _ => 0) cl.1 live
          (fun i _ T _ a' x ha' hx => by
            obtain ⟨x', z, hx', e⟩ := new i a' ha'
            rw [hx] at hx'
            rw [← Option.some.inj hx'] at e
            rw [e, andState_tuples_lt K _ (by rw [(old i x hx).2]; exact hk), add_zero])
        simpa using this
      have d := cl.2.2.2 k g
      unfold deviation at d ⊢
      rw [step (fun τ T => τ.z T g), step (fun τ T => τ.x T g), step (fun τ T => τ.y T g)] at d
      exact d
    · have zero : ∀ f : Tuple C → C.Term → Bit,
          total D st (fun a T => ((a.tuples[k]?).map (f · T)).getD 0) = 0 := fun f =>
        total_zero_of fun T a ha => by
          cases hs : supplier D T with
          | none => simp [hs] at ha
          | some i =>
            simp only [hs, Option.bind_some] at ha
            rw [List.getElem?_eq_none (by rw [(old i a ha).2]; omega)]
            rfl
      unfold deviation
      rw [zero, zero, zero]
      simp

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- In a clean cut after `and` the wires are a sharing of the clear wires after the layer. -/
theorem andNew_correct (D : Coalition C) (st st' : C.Party → Option (ExecState C P)) (s : Sym)
    {mode : ReshareMode}
    (new : ∀ j a', st' j = some a' → ∃ x z, st j = some x ∧ a' = andState hash K mode x z)
    (old : ∀ j x, st j = some x → andGates x = layerGates s.circuits s.layers ∧
      x.tuples.length = s.tupleCounts.length ∧ x.blocks.length = s.blocks.length)
    (clean : Clean D st' → Clean D st)
    {wires : List (List Bit)} {pending : List Bit} (h : Correct D st s wires pending) :
    Correct D st' { s with stage := .layers, layers := s.layers + 1 }
      (layerEval (layerGates s.circuits s.layers) wires) pending := by
  have two : ∀ x : Bit, x + x = 0 := fun x => CharTwo.add_self_eq_zero x
  intro cl'
  have cl := clean cl'
  obtain ⟨hw, _, hlen, hcopy⟩ := h cl
  have supOf : ∀ T, ∃ a' x z, (supplier D T).bind st' = some a' ∧
      (supplier D T).bind st = some x ∧ a' = andState hash K mode x z := by
    intro T
    obtain ⟨i, hs⟩ := supplier_some D T
    obtain ⟨a', ha'⟩ := Option.isSome_iff_exists.1 (cl'.1 i (supplier_honest hs))
    obtain ⟨x, z, hx, e⟩ := new i a' ha'
    exact ⟨a', x, z, by simp [hs, ha'], by simp [hs, hx], e⟩
  choose a' x z hsa hsx hax using supOf
  have tot' : ∀ f : ExecState C P → C.Term → Bit, total D st' f = ∑ T, f (a' T) T := fun f => by
    unfold total
    exact Finset.sum_congr rfl fun T _ => by rw [hsa T]; rfl
  have tot : ∀ f : ExecState C P → C.Term → Bit, total D st f = ∑ T, f (x T) T := fun f => by
    unfold total
    exact Finset.sum_congr rfl fun T _ => by rw [hsx T]; rfl
  have oldT : ∀ T, andGates (x T) = layerGates s.circuits s.layers ∧
      (x T).tuples.length = s.tupleCounts.length ∧ (x T).blocks.length = s.blocks.length := by
    intro T
    cases hs : supplier D T with
    | none =>
      have := hsx T
      rw [hs] at this
      cases this
    | some i =>
      have := hsx T
      rw [hs, Option.bind_some] at this
      exact old i (x T) this
  have blk : ∀ T k, k < s.blocks.length → (a' T).blocks[k]? = some fun T' =>
      ((x T).blocks.getD k fun _ => []) T' ++
        (((layerGates s.circuits s.layers).zipIdx.filter (·.1.1 = k)).map fun q => z T T' q.2) := by
    intro T k hk
    rw [hax T, andState_blocks_get hash K (by rw [(oldT T).2.2]; exact hk), (oldT T).1]
  have flen : ∀ k, ((layerGates s.circuits s.layers).filter (·.1 = k)).length =
      ((layerGates s.circuits s.layers).zipIdx.filter (·.1.1 = k)).length := fun k => by
    rw [← zipIdx_filter_fst, List.length_map]
  refine ⟨fun k w => ?_, fun h' => by simp at h', by rw [layerEval_length, hlen],
    fun k T b hk hb => ?_⟩
  · rw [tot']
    by_cases hk : k < s.blocks.length
    · have hkw : k < wires.length := by rw [hlen]; exact hk
      rw [layerEval_get _ wires hkw]
      simp only [blk _ k hk, Option.map_some, Option.getD_some]
      have hl : ∀ T, (((x T).blocks.getD k fun _ => []) T).length = (wires.getD k []).length :=
        fun T => hcopy k T (x T) hk (hsx T)
      by_cases hw' : w < (wires.getD k []).length
      · rw [List.getD_append _ _ _ _ hw']
        rw [Finset.sum_congr rfl fun T _ => List.getD_append _ _ _ _ (by rw [hl T]; exact hw')]
        rw [← hw k w, tot]
        exact Finset.sum_congr rfl fun T _ => (blocks_cell _ _ _ _).symm
      · have hw2 : (wires.getD k []).length ≤ w := by omega
        rw [List.getD_append_right _ _ _ _ hw2]
        rw [Finset.sum_congr rfl fun T _ =>
          List.getD_append_right _ _ _ _ (by rw [hl T]; exact hw2)]
        simp only [hl]
        set j := w - (wires.getD k []).length
        by_cases hj : j < ((layerGates s.circuits s.layers).zipIdx.filter (·.1.1 = k)).length
        · set q := ((layerGates s.circuits s.layers).zipIdx.filter (·.1.1 = k))[j] with hq
          have qmem : q ∈ (layerGates s.circuits s.layers).zipIdx.filter (·.1.1 = k) :=
            List.getElem_mem hj
          have qk : q.1.1 = k := by simpa using (List.mem_filter.1 qmem).2
          have qG : (layerGates s.circuits s.layers)[q.2]? = some q.1 :=
            List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 qmem).1
          have left : ∀ T, (((layerGates s.circuits s.layers).zipIdx.filter (·.1.1 = k)).map
              fun q => z T T q.2).getD j 0 = z T T q.2 := fun T => by
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
            rfl
          have hj' : j < ((layerGates s.circuits s.layers).filter (·.1 = k)).length := by
            rw [flen]; exact hj
          have gq : ((layerGates s.circuits s.layers).filter (·.1 = k))[j] = q.1 := by
            have := congrArg (·[j]?) (zipIdx_filter_fst (layerGates s.circuits s.layers) k)
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
              List.getElem?_eq_getElem hj', Option.map_some, Option.some.injEq] at this
            exact this.symm
          rw [Finset.sum_congr rfl fun T _ => left T, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_eq_getElem hj', gq]
          simp only [Option.map_some, Option.getD_some]
          have opX : ∀ (sel : Affine × Affine → Affine),
              ∑ T, operandShares K (x T).blocks
                ((layerGates s.circuits s.layers).map fun g => (g.1, sel g.2)) T q.2 =
              (sel q.1.2).eval (wires.getD k []) := by
            intro sel
            have := total_operand K cl.2.1 hw
              ((layerGates s.circuits s.layers).map fun g => (g.1, sel g.2)) q.2
            rw [tot] at this
            rw [this, List.map_map, List.getD_eq_getElem?_getD, List.getElem?_map, qG]
            simp [qk]
          have d := cl'.2.2.2 s.tupleCounts.length q.2
          unfold deviation at d
          rw [tot', tot', tot'] at d
          have tup : ∀ T, (a' T).tuples[s.tupleCounts.length]? =
              some ⟨andX K (x T), andY K (x T), z T, Mpc.andCount (x T), mode⟩ :=
            fun T => by rw [hax T]; exact andState_tuples_at K _ (oldT T).2.1
          simp only [tup, Option.map_some, Option.getD_some] at d
          have eX : ∑ T, andX K (x T) T q.2 = q.1.2.1.eval (wires.getD k []) := by
            rw [← opX (·.1)]
            exact Finset.sum_congr rfl fun T _ => by unfold andX; rw [(oldT T).1]
          have eY : ∑ T, andY K (x T) T q.2 = q.1.2.2.eval (wires.getD k []) := by
            rw [← opX (·.2)]
            exact Finset.sum_congr rfl fun T _ => by unfold andY; rw [(oldT T).1]
          rw [eX, eY] at d
          linear_combination d - two (q.1.2.1.eval (wires.getD k []) *
            q.1.2.2.eval (wires.getD k []))
        · have hj' : ¬ j < ((layerGates s.circuits s.layers).filter (·.1 = k)).length := by
            rw [flen]; exact hj
          rw [List.getD_eq_default _ _ (by rw [List.length_map]; omega)]
          exact Finset.sum_eq_zero fun T _ =>
            List.getD_eq_default _ _ (by rw [List.length_map]; omega)
    · have hkw : ¬ k < wires.length := by rw [hlen]; exact hk
      have none : ∀ T, (a' T).blocks[k]? = none := fun T => by
        apply List.getElem?_eq_none
        rw [hax T, andState_blocks_length, (oldT T).2.2]
        omega
      simp only [none, Option.map_none, Option.getD_none, Finset.sum_const_zero]
      rw [List.getD_eq_default (layerEval (layerGates s.circuits s.layers) wires) []
        (by rw [layerEval_length]; omega)]
      rfl
  · have hb' : b = a' T := Option.some.inj (hb.symm.trans (hsa T))
    subst hb'
    have hkw : k < wires.length := by rw [hlen]; exact hk
    rw [layerEval_get _ wires hkw, List.getD_eq_getElem?_getD, blk T k hk]
    simp only [Option.getD_some, List.length_append, List.length_map]
    rw [hcopy k T (x T) hk (hsx T), flen]

end CorrectRun

section CorrectClause

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The sharing part of the clause `correct` after the two rounds. -/
private theorem andCorrectAfter : AndCorrectAfter real K P := by
  intro R σ pre s cL cR a b set sent1 sent2 cs hf hl hc hL hR
  obtain ⟨_, _, hd, rel, _, _, _⟩ := set
  have clearEq : andClear cs = { cs with
      wires := layerEval (layerGates s.circuits s.layers) cs.wires
      shadow := layerEval (layerGates s.circuits s.layers) cs.shadow
      layer := cs.layer + 1 } := by
    unfold andClear
    rw [ite_eq_right (by simp [hf]), ite_eq_left (by rw [hl, hc]; exact hd), hl, hc]
  rw [clearEq]
  have run : ∀ (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (PrssOutput C Bit))
      (ctx : C.Party → Context C) {wires : List (List Bit)} {pending : List Bit},
      (∀ i ∈ R.D.1, st i = none) → (∀ i x, st i = some x → Scheduled s (R.label pre) (ctx i) x) →
      (∀ i, (ctx i).self = i) → Correct R.D st s wires pending →
      Correct R.D (andNew real K R.D st rs sent1 sent2)
        { s with stage := .layers, layers := s.layers + 1 }
        (layerEval (layerGates s.circuits s.layers) wires) pending := by
    intro st rs ctx wires pending corrupt sched self h
    have new : ∀ j a', andNew real K R.D st rs sent1 sent2 j = some a' → ∃ x z, st j = some x ∧
        a' = andState (hiddenHash real R.D) K .collector x z := fun j a' ha' => by
      obtain ⟨_, x, _, hx, _, _, e⟩ := andNew_some ha'
      exact ⟨x, _, hx, e⟩
    have len : ∀ j x, st j = some x → x.tuples.length = s.tupleCounts.length := fun j x hx => by
      have := congrArg List.length (sched j x hx).2.2.2.2.1
      simpa using this
    refine andNew_correct _ K R.D st _ s new
      (fun j x hx => ⟨(sched j x hx).andGates, len j x hx, (sched j x hx).2.2.1⟩) ?_ h
    exact andNew_clean _ K R.D st _ s.tupleCounts.length new
      (fun j x hx => ⟨by rw [(sched j x hx).1, self], len j x hx⟩)
      (fun i j x y hx hy => by rw [(sched i x hx).andGates, (sched j y hy).andGates]) corrupt
  exact ⟨run cL.1.2 a.1 _ (fun i hi => (rel.corrupt i hi).1) rel.scheduleL (fun _ => rfl) hL,
    run cR.1.2 b.1 _ (fun i hi => (rel.corrupt i hi).2) rel.scheduleR (fun _ => rfl) hR⟩

/-- The relation after the two rounds of `and` in the collector mode. -/
private theorem andCollectorAfter : AndCollectorAfter real K P :=
  andCollectorAfter_of real K (andKnownAfter real K) (andLackedAfter real K)
    (andDeviationsAfter real K) (andCorrectAfter real K) (andRecordedAfter real K)

/-- The contract of `and` in the collector mode. -/
theorem andContract_collector [Fintype E] (streams : StreamsSettle hs C real) :
    AndContract real K .collector P :=
  andContract_collector_of real K streams (andCollectorAfter real K)

end CorrectClause

end ThresholdLeanXmss.Mpc

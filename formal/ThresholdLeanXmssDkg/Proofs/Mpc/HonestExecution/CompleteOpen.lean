module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteAnd
public import ThresholdLeanXmssDkg.Proofs.Mpc.ViewLength

/-!
# The completeness step of `open`

In an honest run with a clean cut each holder of a term has the same copy.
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

/-! ## Lists -/

section Lists

/-- The bits of one vector of a concatenation of vectors of one length. -/
theorem getD_flatMap_vector {α : Type} [BEq α] [LawfulBEq α] (F : α → ℕ → Bit) (count : ℕ) {g : ℕ}
    (hg : g < count) {T : α} :
    ∀ l : List α, T ∈ l →
      (l.flatMap fun T' => vector count (F T')).getD (count * l.idxOf T + g) 0 = F T g
  | [], h => absurd h (List.not_mem_nil)
  | T' :: l, h => by
    rw [List.flatMap_cons]
    by_cases e : T' = T
    · subst e
      rw [List.idxOf_cons_self, mul_zero, zero_add, List.getD_append _ _ _ _
        (by simp [vector, hg])]
      simp [vector, List.getD_eq_getElem?_getD, hg]
    · have hl : T ∈ l := (List.mem_cons.1 h).resolve_left (Ne.symm e)
      rw [List.idxOf_cons_ne _ e, List.getD_append_right _ _ _ _ (by simp [vector]; nlinarith)]
      have len : (vector count (F T')).length = count := by simp [vector]
      rw [len, show count * (l.idxOf T + 1) + g - count = count * l.idxOf T + g by
        rw [mul_add, mul_one]; omega]
      exact getD_flatMap_vector F count hg l hl

/-- Filtering a list of pairs of a list and its image. -/
theorem filterMap_zip_map {α β : Type} (b : α → Bool) (g : α → β)
    (q : α × β → Option β) (hq : ∀ a d, q (a, d) = if b a then some d else none) :
    ∀ l : List α, (l.zip (l.map g)).filterMap q = (l.filter b).map g
  | [] => rfl
  | a :: l => by
    rw [List.map_cons, List.zip_cons_cons, List.filterMap_cons, hq, List.filter_cons]
    cases h : b a
    · simp [filterMap_zip_map b g q hq l]
    · simp [filterMap_zip_map b g q hq l]

/-- A value of the image of a list, at the index of a member. -/
theorem getElem?_map_idxOf {α β : Type} [BEq α] [LawfulBEq α] (g : α → β) {T : α} {l : List α}
    (h : T ∈ l) : (l.map g)[l.idxOf T]? = some (g T) := by
  simp [List.getElem?_map, List.getElem?_idxOf h]

/-- A member of a filtered list, at its index in the same filter with another instance. -/
theorem getElem?_filter_idxOf {α : Type} [BEq α] [LawfulBEq α] {b₁ b₂ : α → Bool}
    (hb : ∀ a, b₁ a = b₂ a) {T : α} {l : List α} (h : T ∈ l.filter b₂) :
    (l.filter b₁)[(l.filter b₂).idxOf T]? = some T := by
  rw [List.filter_congr fun a _ => hb a]
  exact List.getElem?_idxOf h

/-- The lookup in a list of pairs of a list and its image. -/
theorem lookup_zip_map {α β : Type} [BEq α] [LawfulBEq α] (g : α → β) {T : α} :
    ∀ l : List α, T ∈ l → (l.zip (l.map g)).lookup T = some (g T)
  | [], h => absurd h (List.not_mem_nil)
  | a :: l, h => by
    rw [List.map_cons, List.zip_cons_cons]
    by_cases e : T = a
    · subst e
      simp [List.lookup]
    · have hl : T ∈ l := (List.mem_cons.1 h).resolve_left e
      have ne : (T == a) = false := by simpa using e
      simp only [List.lookup, ne]
      exact lookup_zip_map g l hl

/-- Two vectors are equal when their bits below the length are equal. -/
theorem vector_congr {R : Type} {count : ℕ} {f f' : ℕ → R} (h : ∀ g < count, f g = f' g) :
    vector count f = vector count f' := by
  unfold vector
  exact List.map_congr_left fun g hg => h g (List.mem_range.1 hg)

end Lists

/-! ## The test of the hashes -/

section Test

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The hashes of the copies that operator `h` holds and does not own, at their values in the
world `W`. -/
def heldDigests (W : World hs C) (h : C.Party) (v : Shares C Bit) (count : ℕ) : List Seed :=
  C.terms.map fun T => settledValue W (Dkg.liftStreams (C := C)
    (if h ∈ C.holders T ∧ K.owner T ≠ h then real.copy (vector count (v T)) else pure zeroSeed))
    zeroSeed

/-- The hashes of the received copies of operator `j`, at their values in the world `W`. -/
def receivedDigests (W : World hs C) (j : C.Party) (copy : Shares C Bit) (count : ℕ) :
    List Seed :=
  C.terms.map fun T => settledValue W (Dkg.liftStreams (C := C)
    (if j ∈ C.holders T then pure zeroSeed else real.copy (vector count (copy T)))) zeroSeed

/-- When each holder of a term has one copy and each other operator sends its outbox of `open`,
operator `j` receives the copy of each term from its owner. -/
private theorem openCopy_honest (j : C.Party) (inbox : Mail C E) (V : C.Party → Shares C Bit)
    (count : ℕ) (ds : C.Party → List Seed)
    (hin : ∀ h, h ≠ j → inbox h = openOut K h (V h) count (ds h) j)
    (same : ∀ h h' T, h ∈ C.holders T → h' ∈ C.holders T → V h T = V h' T)
    (T : C.Term) (g : ℕ) (hg : g < count) :
    openCopy K j (V j) count inbox T g = V (K.owner T) T g := by
  unfold openCopy
  by_cases hj : j ∈ C.holders T
  · rw [ite_eq_left hj, same j (K.owner T) T hj (K.owner_held T)]
  · rw [ite_eq_right hj]
    have ne : K.owner T ≠ j := fun e => hj (e ▸ K.owner_held T)
    simp only
    rw [hin _ ne]
    unfold openOut
    rw [ite_eq_right (Ne.symm ne)]
    simp only [Msg.part, List.getElem?_cons_zero, Msg.bitAt]
    exact getD_flatMap_vector (V (K.owner T)) count hg _
      (by exact List.mem_filter.2 ⟨mem_terms T, decide_eq_true ⟨hj, rfl⟩⟩)

/-- When each holder of a term has one copy, each other operator sends its outbox of `open` with
the hashes of its copies, and operator `j` hashes its received copies, the test of `open`
passes. -/
private theorem openOk_honest (j : C.Party) (inbox : Mail C E) (V : C.Party → Shares C Bit)
    (count : ℕ) (W : World hs C)
    (hin : ∀ h, h ≠ j →
      inbox h = openOut K h (V h) count (heldDigests real K W h (V h) count) j)
    (same : ∀ h h' T, h ∈ C.holders T → h' ∈ C.holders T → V h T = V h' T) :
    openOk K j inbox (receivedDigests real W j (openCopy K j (V j) count inbox) count) := by
  intro T hjT h hh hne
  have ne : h ≠ j := fun e => hjT (e ▸ hh)
  simp only
  rw [hin h ne]
  unfold openOut
  rw [ite_eq_right (Ne.symm ne)]
  simp only [Msg.part, List.getElem?_cons_succ, List.getElem?_cons_zero, Msg.hashesOf]
  unfold heldDigests receivedDigests
  rw [filterMap_zip_map (fun T' => decide (j ∉ C.holders T' ∧ h ∈ C.holders T' ∧ K.owner T' ≠ h))
      _ _ (fun a d => by
        by_cases hp : j ∉ C.holders a ∧ h ∈ C.holders a ∧ K.owner a ≠ h <;> simp [hp]),
    List.getElem?_map, getElem?_filter_idxOf ?_ ?_, Option.map_some,
    lookup_zip_map _ _ (mem_terms T), ite_eq_left ⟨hh, Ne.symm hne⟩, ite_eq_right hjT]
  rotate_left
  · exact fun a => decide_eq_decide.2 Iff.rfl
  · exact List.mem_filter.2 ⟨mem_terms T, decide_eq_true ⟨hjT, hh, Ne.symm hne⟩⟩
  congr 3
  congr 1
  refine vector_congr fun g hg => ?_
  rw [openCopy_honest K j inbox V count _ hin same T g hg]
  exact congrFun (same h (K.owner T) T hh (K.owner_held T)) g

end Test

/-! ## The round of `open` in an honest run -/

section Round

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The hashes of the held copies that operator `h` does not own, as one computation. -/
def heldComp (h : C.Party) (v : Shares C Bit) (count : ℕ) :
    OracleComp (unifSpec + StreamWorld hs C) (List Seed) :=
  C.terms.mapM fun T => Dkg.liftStreams (C := C)
    (if h ∈ C.holders T ∧ K.owner T ≠ h then real.copy (vector count (v T)) else pure zeroSeed)

/-- The hashes of the received copies of operator `j`, as one computation. -/
def receivedComp (j : C.Party) (copy : Shares C Bit) (count : ℕ) :
    OracleComp (unifSpec + StreamWorld hs C) (List Seed) :=
  C.terms.mapM fun T => Dkg.liftStreams (C := C)
    (if j ∈ C.holders T then pure zeroSeed else real.copy (vector count (copy T)))

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Lifting into the stream world preserves a pure result. -/
theorem liftStreams_pure {α : Type} (a : α) :
    Dkg.liftStreams (C := C) (pure a : OracleComp (unifSpec + hs) α) = pure a := by
  simp [Dkg.liftStreams]

/-- If copy hashes settle, the computation of held-copy digests replays from the resulting
cache. -/
theorem cachedRun_heldComp (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (h : C.Party) (v : Shares C Bit) (count : ℕ) : CachedRun (heldComp real K h v count) := by
  refine CachedRun.mapM _ fun T _ => ?_
  split
  · exact cachedRun_liftStreams (copies _)
  · rw [liftStreams_pure]
    exact cachedRun_pure _

omit [Field E] [Algebra Bit E] in
/-- If copy hashes settle, the computation of received-copy digests replays from the resulting
cache. -/
theorem cachedRun_receivedComp (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (j : C.Party) (copy : Shares C Bit) (count : ℕ) :
    CachedRun (receivedComp real j copy count) := by
  refine CachedRun.mapM _ fun T _ => ?_
  split
  · rw [liftStreams_pure]
    exact cachedRun_pure _
  · exact cachedRun_liftStreams (copies _)

/-- The real local opening step computes the hashes of the operator's held copies. -/
theorem openLoc_eq
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E]
    (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (D : Coalition C) (a : ExecState C P) :
    openLoc K (hiddenHash real D) none a = heldComp real K a.ctx.self a.pending.1 a.pending.2 := by
  unfold openLoc heldComp
  rw [openDigests_hiddenHash]
  unfold openDigests
  rw [liftStreams_mapM]
  rfl

/-- After the exchange, the real opening step checks the hashes of received copies before
storing the reconstructed output. -/
theorem openPost_eq
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {E : Type} {P : Type} [Field E] [Algebra Bit E]
    (real : Hash C (OracleComp (unifSpec + hs))) (K : Constants C E) (D : Coalition C) (store : List (List Bit) → P → P) (a : ExecState C P)
    (r : List Seed) (inbox : Mail C E) :
    openPost K (hiddenHash real D) none store a r inbox =
      (fun cds => if openOk K a.ctx.self inbox cds then
          some (openState a store (openCopy K a.ctx.self a.pending.1 a.pending.2 inbox))
        else none) <$>
        receivedComp real a.ctx.self (openCopy K a.ctx.self a.pending.1 a.pending.2 inbox)
          a.pending.2 := by
  unfold openPost receivedComp
  rw [openCheck_hiddenHash]
  unfold openCheck
  rw [liftStreams_mapM]
  rfl

/-- The inbox of operator `j` in the round of `open`. -/
def openInbox (D : Coalition C) (store : List (List Bit) → P → P)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (List Seed))
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox D sent (fun k => roundStep
    ((cutRound (openLoc K (hiddenHash real D) none) (openOutOf (E := E) K none)
      (openPost K (hiddenHash real D) none store) st).2.1 k)
    ((cutRound (openLoc K (hiddenHash real D) none) (openOutOf (E := E) K none)
      (openPost K (hiddenHash real D) none store) st).2.2 k) (rs k)) j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The inbox contains the opening message of each live honest sender with a local result. -/
theorem openInbox_honest {D : Coalition C} {store : List (List Bit) → P → P}
    {st : C.Party → Option (ExecState C P)} {rs : C.Party → Option (List Seed)}
    {sent : C.Party → C.Party → Option (Msg E)} {j k : C.Party} {x : ExecState C P}
    {r : List Seed} (hk : k ∉ D.1) (hx : st k = some x) (hr : rs k = some r) :
    openInbox real K D store st rs sent j k =
      openOut K x.ctx.self x.pending.1 x.pending.2 r j := by
  simp [openInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, hx, openOutOf,
    openedShares]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
private theorem openOut_isAbort (i : C.Party) (v : Shares C Bit) (count : ℕ) (ds : List Seed)
    (j : C.Party) : Msg.isAbort (openOut (E := E) K i v count ds j) = false := by
  unfold openOut
  split <;> rfl

/-- The honest local steps cache the hashes of the live operators' held copies and preserve the
stream cache. -/
private theorem openLocals_facts (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1) (store : List (List Bit) → P → P)
    (st : C.Party → Option (ExecState C P)) (w : World hs C)
    (z : (C.Party → Option (List Seed)) × World hs C)
    (h : z ∈ support ((OverPermutation.sequenceFin (roundLocal worldRoles D
      (cutRound (openLoc K (hiddenHash real D) none) (openOutOf (E := E) K none)
        (openPost K (hiddenHash real D) none store) st).1)).run w)) :
    (w ≤ z.2 ∧ z.2.2 = w.2) ∧ ∀ i, (st i = none → z.1 i = none) ∧
      ∀ x, st i = some x → ∃ ds, z.1 i = some ds ∧
        Settled z.2 (heldComp real K x.ctx.self x.pending.1 x.pending.2) ds := by
  refine support_sequenceFin (fun a b => a ≤ b ∧ b.2 = a.2) (fun _ => ⟨le_rfl, rfl⟩)
    (fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun (i : C.Party) (o : Option (List Seed)) (w' : World hs C) =>
      (st i = none → o = none) ∧ ∀ x, st i = some x → ∃ ds, o = some ds ∧
        Settled w' (heldComp real K x.ctx.self x.pending.1 x.pending.2) ds)
    (fun i o w₁ w₂ hq hle => ⟨hq.1, fun x hx => by
      obtain ⟨ds, h1, h2⟩ := hq.2 x hx
      exact ⟨ds, h1, h2.mono hle.1⟩⟩) _ (fun i w' z' hz' => ?_) w z h
  unfold roundLocal cutRound at hz'
  rw [ite_eq_right (honest i)] at hz'
  cases hx : st i with
  | none =>
    simp only [hx, Option.map_none, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨⟨le_rfl, rfl⟩, fun _ => rfl, fun x h => by cases h⟩
  | some x =>
    simp only [hx, Option.map_some, worldRoles, StateT.run_map, support_map] at hz'
    obtain ⟨p, hp, rfl⟩ := hz'
    rw [openLoc_eq] at hp
    obtain ⟨same, settled⟩ := cachedRun_heldComp real K copies _ _ _ w' p hp
    refine ⟨⟨run_support_le _ w' p hp, same⟩, ⟨(fun h => nomatch h), fun y hy => ?_⟩⟩
    obtain rfl := Option.some.inj hy
    exact ⟨p.1, rfl, settled⟩

/-- Opening preserves the stream cache. A surviving operator with no abort frame checks its
received copies against hashes in the final cache before updating its state. -/
private theorem openRest_facts (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (D : Coalition C) (honest : ∀ i : C.Party, i ∉ D.1) (net₀ : NetAdversary hs C E)
    (store : List (List Bit) → P → P) (state : net₀.State)
    (st : C.Party → Option (ExecState C P)) (rs : C.Party → Option (List Seed)) (w : World hs C)
    (z : ((liftNet net₀).State × (C.Party → Option (ExecState C P))) × World hs C)
    (hz : z ∈ support ((roundRest D (liftNet net₀) (openLoc K (hiddenHash real D) none)
      (openOutOf (E := E) K none) (openPost K (hiddenHash real D) none store) state st rs).run w)) :
    (w ≤ z.2 ∧ z.2.2 = w.2) ∧
      ((∀ i, i ∉ D.1 → rs i = none) ∧ z.1.2 = (fun _ => none) ∨
        ∃ sent : C.Party → C.Party → Option (Msg E), ∀ j,
          (z.1.2 j = none ∨ ∃ x copy, st j = some x ∧ z.1.2 j = some (openState x store copy)) ∧
          ∀ x r, st j = some x → rs j = some r →
            (C.parties.any fun k => Msg.isAbort (openInbox real K D store st rs sent j k)) =
              false →
            ∃ cds, Settled z.2 (receivedComp real x.ctx.self
              (openCopy K x.ctx.self x.pending.1 x.pending.2
                (openInbox real K D store st rs sent j)) x.pending.2) cds ∧
              z.1.2 j = if openOk K x.ctx.self (openInbox real K D store st rs sent j) cds then
                some (openState x store (openCopy K x.ctx.self x.pending.1 x.pending.2
                  (openInbox real K D store st rs sent j)))
              else none) := by
  unfold roundRest at hz
  by_cases dead : ∀ i, i ∉ D.1 → rs i = none
  · rw [ite_eq_left dead] at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨le_rfl, rfl⟩, Or.inl ⟨dead, rfl⟩⟩
  rw [ite_eq_right dead, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hy' : w ≤ y.2 ∧ y.2.2 = w.2 := by
    change y ∈ support ((simulateQ worldImpl (Dkg.liftStreams (C := C) (net₀.round state _))).run
      w) at hy
    exact ⟨run_support_le _ w y hy, liftStreams_support_snd _ w y hy⟩
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨os, hos, hz⟩ := hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have fin := support_sequenceFin (fun a b => a ≤ b ∧ b.2 = a.2) (fun _ => ⟨le_rfl, rfl⟩)
    (fun _ _ _ h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩)
    (fun (j : C.Party) (o : Option (ExecState C P)) (W : World hs C) =>
      (o = none ∨ ∃ x copy, st j = some x ∧ o = some (openState x store copy)) ∧
      ∀ x r, st j = some x → rs j = some r →
        (C.parties.any fun k => Msg.isAbort (openInbox real K D store st rs y.1.2 j k)) =
          false →
        ∃ cds, Settled W (receivedComp real x.ctx.self
          (openCopy K x.ctx.self x.pending.1 x.pending.2
            (openInbox real K D store st rs y.1.2 j)) x.pending.2) cds ∧
          o = if openOk K x.ctx.self (openInbox real K D store st rs y.1.2 j) cds then
            some (openState x store (openCopy K x.ctx.self x.pending.1 x.pending.2
              (openInbox real K D store st rs y.1.2 j)))
          else none)
    (fun j o W W' hq hle => ⟨hq.1, fun x r hx hr ab => by
      obtain ⟨cds, h1, h2⟩ := hq.2 x r hx hr ab
      exact ⟨cds, h1.mono hle.1, h2⟩⟩) _ (fun j w' z' hz' => ?_) y.2 os hos
  · exact ⟨⟨hy'.1.trans fin.1.1, fin.1.2.trans hy'.2⟩, Or.inr ⟨y.1.2, fin.2⟩⟩
  unfold roundFinish at hz'
  cases hr : rs j with
  | none =>
    simp only [hr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun x r _ h => nomatch h⟩
  | some r =>
    simp only [hr, ite_eq_right (honest j)] at hz'
    split_ifs at hz' with ab
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun x r' _ _ h => (Bool.false_ne_true (h.symm.trans ab)).elim⟩
    cases hx : st j with
    | none =>
      simp only [cutRound, hx, worldRoles, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun x r' h => nomatch h⟩
    | some x =>
      rw [cutRound_post _ _ _ hx] at hz'
      simp only [worldRoles] at hz'
      rw [openPost_eq, simulateQ_map, StateT.run_map, support_map] at hz'
      obtain ⟨p, hp, rfl⟩ := hz'
      obtain ⟨same, settled⟩ := cachedRun_receivedComp real copies _ _ _ w' p hp
      refine ⟨⟨run_support_le _ w' p hp, same⟩, ?_, fun x' r' hx' _ _ => ?_⟩
      · show (if openOk K x.ctx.self (openInbox real K D store st rs y.1.2 j) p.1 then
            some (openState x store (openCopy K x.ctx.self x.pending.1 x.pending.2
              (openInbox real K D store st rs y.1.2 j))) else none) = none ∨
          ∃ x' copy, some x = some x' ∧
            (if openOk K x.ctx.self (openInbox real K D store st rs y.1.2 j) p.1 then
              some (openState x store (openCopy K x.ctx.self x.pending.1 x.pending.2
                (openInbox real K D store st rs y.1.2 j))) else none) =
              some (openState x' store copy)
        split_ifs
        · exact Or.inr ⟨x, _, rfl, rfl⟩
        · exact Or.inl rfl
      · obtain rfl := Option.some.inj hx'
        exact ⟨p.1, settled, rfl⟩

end Round

/-! ## The step -/

section Step

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- The clear evaluation after `open`. -/
def openClear (store : List (List Bit) → P → P) (cs : ClearState P) : ClearState P :=
  if cs.failed then cs
  else ⟨[], [], [], 0, ([], []),
    store (parts (cs.circuits.map (·.outputs.length)) fun g => cs.pending.1.getD g 0) cs.pub,
    cs.openings ++ [cs.pending], false⟩

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- Clear opening updates the clear state without an oracle call. -/
theorem clearStep_open_eq (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) (store : List (List Bit) → P → P)
    (cs : ClearState P) :
    Instr.clearStep hash seeds second cs (.open store) = pure (openClear store cs) := by
  unfold Instr.clearStep openClear
  by_cases hf : cs.failed = true
  · simp [hf]
  · simp [hf, Instr.clear]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- An opened vector in parts depends only on its bits below the sum of the widths. -/
theorem parts_congr (W : List ℕ) {f f' : ℕ → Bit} (h : ∀ g < W.sum, f g = f' g) :
    parts W f = parts W f' := by
  unfold parts
  refine List.map_congr_left fun ⟨width, k⟩ hmem => vector_congr fun g hg => h _ ?_
  have e := List.mem_zipIdx_iff_getElem?.1 hmem
  simp only at e
  obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.1 e
  have sum := List.sum_take_add_sum_drop W k
  rw [List.drop_eq_getElem_cons hk, List.sum_cons, hw] at sum
  omega

omit [Field E] [Algebra Bit E] in
private theorem Run.label_open (R : Run C P) {pre : Program P} {s : Sym}
    (hsym : pre.symFrom Sym.start = some s) (store : List (List Bit) → P → P) :
    R.label (pre ++ [.open store]) = R.label pre := by
  simp [Run.label, Program.labels, sumFrom_append_single _ hsym, Instr.labels]

/-- The lemma of `open` for completeness, with no error. The premise `copies` says that each
result of the copy hash is cached after the call. -/
theorem completeStep_open (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (mode : ReshareMode) (store : List (List Bit) → P → P) :
    CompleteStep real K mode (P := P) (.open store) fun _ => 0 := by
  intro R _ empty s s' pre next _ hsym net hnet (c : Cut C P (World hs C) net.State) inv fuel hfuel
  obtain ⟨corrupt, s₀, hs₀, sched, fresh, cs, hcs, good⟩ := inv
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .checked ∧
      ({ s₀ with stage := .idle, blocks := [], layers := 0, batches := s₀.batches + 1 } : Sym) =
        s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have honest : ∀ i : C.Party, i ∉ R.D.1 := fun i => by simp [empty, noCoalition]
  show Pr{let c' ← (phase worldRoles R.D net fuel
      (Program.exec (hiddenHash real R.D) K mode none [Instr.open store]) c)}[
        ¬ R.CompleteInv real net.State (pre ++ [Instr.open store]) c'] ≤ 0
  have one : 1 ≤ fuel := by
    have h := hfuel
    simp only [Program.rounds, Program.sumFrom, Instr.rounds, next] at h
    simpa using h
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [phase_oneRound_on R.D net k _ (openLoc K (hiddenHash real R.D) none)
      (openOutOf (E := E) K none) (openPost K (hiddenHash real R.D) none store) c
      (fun i x hx => exec_open' K (hiddenHash real R.D) mode none store x)]
  refine le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
  subst hnet
  unfold roundForm at hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨a, ha, hz⟩ := hz
  obtain ⟨⟨growA, sameA⟩, locs⟩ := openLocals_facts real K copies R.D honest store c.1.2 c.2 a ha
  obtain ⟨⟨growZ, sameZ⟩, rest⟩ := openRest_facts real K copies R.D honest honestNet store c.1.1
    c.1.2 a.1 a.2 z hz
  have label := R.label_open hs₀ store
  have hw : c.2 ≤ z.2 := growA.trans growZ
  have settled : Settled z.2 (R.clearReal real (pre ++ [Instr.open store])) (openClear store cs) := by
    rw [Run.clearReal_append]
    exact (hcs.mono hw).bind (by rw [clearStep_open_eq]; exact Settled.of_pure _ _)
  have shape : ∀ j a', z.1.2 j = some a' → ∃ x copy, c.1.2 j = some x ∧
      a' = openState x store copy := by
    intro j a' h
    rcases rest with ⟨_, e⟩ | ⟨sent, hj⟩
    · rw [e] at h
      cases h
    · rcases (hj j).1 with e | ⟨x, copy, hx, e⟩
      · rw [e] at h
        cases h
      · rw [e] at h
        exact ⟨x, copy, hx, (Option.some.inj h).symm⟩
  refine ⟨fun i hi => absurd hi (honest i),
    { s₀ with stage := .idle, blocks := [], layers := 0, batches := s₀.batches + 1 },
    symFrom_append_single hs₀ (by simp [Instr.next, hst]), fun j a' h => ?_, fun x hx win => ?_, openClear store cs, settled, fun hf => ?_⟩
  · obtain ⟨x, copy, hx, rfl⟩ := shape j a' h
    rw [label]
    exact (sched j x hx).open store copy
  · rw [label]
    rw [sameZ.trans sameA] at hx
    exact fresh x hx win
  have hf' : cs.failed = false := by
    by_contra h'
    have h1 : cs.failed = true := by simpa using h'
    simp [openClear, h1] at hf
  have eqClear : openClear store cs = ⟨[], [], [], 0, ([], []),
      store (parts (cs.circuits.map (·.outputs.length)) fun g => cs.pending.1.getD g 0) cs.pub,
      cs.openings ++ [cs.pending], false⟩ := by
    simp [openClear, hf']
  rw [eqClear]
  obtain ⟨clean, hcirc, hcorr, hpub⟩ := good hf'
  choose x hx using fun k => Option.isSome_iff_exists.1 (clean.1 k (honest k))
  have selfK : ∀ k, (x k).ctx.self = k := fun k => by rw [(sched k (x k) (hx k)).1]; rfl
  set count := s₀.pendingWidth
  have cnt : ∀ k, (x k).pending.2 = count := fun k => (sched k (x k) (hx k)).2.2.2.2.2.1
  choose ds hds hdsS using fun k => (locs k).2 (x k) (hx k)
  have same : ∀ h h' T, h ∈ C.holders T → h' ∈ C.holders T →
      (x h).pending.1 T = (x h').pending.1 T :=
    fun h h' T hh hh' => (clean.2.2.1 h h' (x h) (x h') (hx h) (hx h') T hh hh').2.2.1
  obtain ⟨sent, hj⟩ := rest.resolve_left fun ⟨dead, _⟩ => by
    obtain ⟨i₀, hi₀⟩ := exists_honest R.D
    have e := (hds i₀).symm.trans (dead i₀ hi₀)
    cases e
  set inbox := openInbox real K R.D store c.1.2 a.1 sent
  have heldEq : ∀ h, ds h = heldDigests real K z.2 h (x h).pending.1 count := fun h => by
    have := (Settled.mapM_inv zeroSeed C.terms ((hdsS h).mono growZ)).2
    rw [this, selfK h, cnt h]
    rfl
  have hin : ∀ j h, h ≠ j → inbox j h =
      openOut K h (x h).pending.1 count (heldDigests real K z.2 h (x h).pending.1 count) j :=
    fun j h _ => by
      rw [show inbox j h = _ from openInbox_honest real K (honest h) (hx h) (hds h), selfK h,
        cnt h, heldEq h]
  have newState : ∀ j, z.1.2 j = some (openState (x j) store
      (openCopy K j (x j).pending.1 count (inbox j))) := by
    intro j
    have ab : (C.parties.any fun k => Msg.isAbort (inbox j k)) = false :=
      List.any_eq_false.2 fun l _ => by
        rw [show inbox j l = _ from openInbox_honest real K (honest l) (hx l) (hds l),
          openOut_isAbort]
        simp
    obtain ⟨cds, hcds, e⟩ := (hj j).2 (x j) (ds j) (hx j) (hds j) ab
    have cdsEq := (Settled.mapM_inv zeroSeed C.terms hcds).2
    rw [e, selfK j, cnt j]
    rw [selfK j, cnt j] at cdsEq
    rw [ite_eq_left (by
      rw [cdsEq]
      exact openOk_honest real K j (inbox j) (fun k => (x k).pending.1) count z.2 (hin j) same)]
  have zeroT : ∀ (F : ExecState C P → C.Term → Bit),
      (∀ y copy T, F (openState y store copy) T = 0) → total R.D z.1.2 F = 0 :=
    fun F hF => total_eq_zero R.D z.1.2 fun i a' h T => by
      rw [newState i] at h
      obtain rfl := Option.some.inj h
      exact hF _ _ T
  have live : AllLive R.D z.1.2 := fun j _ => by rw [newState j]; rfl
  refine ⟨⟨live, supplied_of_live live, fun i j a' b' ha' hb' T _ _ => ?_, fun k g => ?_⟩, rfl,
    fun _ => ⟨fun k w => ?_, fun h => ?_, rfl, fun k T a' hk => absurd hk (by simp)⟩,
    fun j a' h => ?_⟩
  · rw [newState i] at ha'
    rw [newState j] at hb'
    obtain rfl := Option.some.inj ha'
    obtain rfl := Option.some.inj hb'
    exact ⟨rfl, List.Forall₂.nil, rfl, rfl⟩
  · unfold deviation
    rw [zeroT _ fun _ _ _ => rfl, zeroT _ fun _ _ _ => rfl, zeroT _ fun _ _ _ => rfl]
    simp
  · rw [zeroT _ fun _ _ _ => rfl]
    simp
  · simp at h
  · rw [newState j] at h
    obtain rfl := Option.some.inj h
    show store _ (x j).pub = store _ cs.pub
    rw [hpub j (x j) (hx j), (sched j (x j) (hx j)).circuits, hcirc]
    congr 1
    refine parts_congr _ fun g hg => ?_
    have hg' : g < count := by
      have e : count = (circuitOutputs s₀.circuits).length := by
        simp [count, Sym.pendingWidth, hst]
      rw [e, length_circuitOutputs]
      exact hg
    rw [← (hcorr clean).2.1 (Or.inr (Or.inr hst)) g]
    unfold total
    refine Finset.sum_congr rfl fun T _ => ?_
    obtain ⟨i, hs⟩ := supplier_some R.D T
    rw [hs, Option.bind_some, hx i]
    simp only [Option.map_some, Option.getD_some]
    rw [openCopy_honest K j (inbox j) (fun k => (x k).pending.1) count _ (hin j) same T g hg',
      same (K.owner T) i T (K.owner_held T) (supplier_holds hs)]

end Step

end ThresholdLeanXmss.Mpc

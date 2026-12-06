module

public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.CompleteOpen
public import ThresholdLeanXmssDkg.Proofs.Mpc.Outputs

/-!
# The correctness step of `open`

A phase only grows the world, so a collision of the copy hash stays.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E P : Type}

section Lift

variable (real : Hash C (OracleComp (unifSpec + hs))) [Field E] [Algebra Bit E]
  (K : Constants C E) (mode : ReshareMode)

omit [Field E] [Algebra Bit E] in
/-- A phase of the proof world only grows the world. -/
private theorem phase_world_le (D : Coalition C) (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (x : ExecM (StreamWorld hs C) C E P Unit) (c : Cut C P (World hs C) net.State)
    (z : Cut C P (World hs C) net.State) (hz : z ∈ support (phase worldRoles D net fuel x c)) :
    c.2 ≤ z.2 :=
  (phase_out D net fuel x c (fun _ _ => True) (fun _ _ _ _ st _ => by
    cases st with
    | done out => exact fun _ _ => trivial
    | wait _ resume => exact fun _ _ _ _ _ => trivial
    | call _ _ => trivial) z hz).1

/-- A smaller world has no collision of the copy hash when a larger one has none. -/
private theorem NoCopyCollision.mono {w w' : World hs C} (h : NoCopyCollision real w') (le : w ≤ w') :
    NoCopyCollision real w :=
  fun x y d hl hx hy => h x y d hl (hx.mono le) (hy.mono le)

/-- A step that keeps the facts of correctness keeps them up to a collision of the copy hash,
with the same error. -/
theorem CorrectStep.upTo {Bounded : NetAdversary (StreamWorld hs C) C E → Prop}
    {err : Sym → Instr P → ℝ≥0∞} {i : Instr P} (h : CorrectStep real K mode Bounded err i) :
    CorrectStepUpTo real K mode Bounded err i := by
  intro R proper s s' pre next path hsym net hnet bounded (c : Cut C P (World hs C) net.State)
    inv fuel hfuel
  by_cases hc : NoCopyCollision real c.2
  · exact le_trans (prEvent_mono _ _ _ fun z hz h' => hz fun _ => h')
      (h R proper s s' pre next path hsym net hnet bounded c ⟨inv.1, inv.2 hc⟩ fuel hfuel)
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
      (by simp)
    exact fun hz' => absurd (NoCopyCollision.mono real hz' (phase_world_le R.D net fuel _ c z hz)) hc

end Lift

/-! ## The round of `open` with a coalition -/

section Round

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

/-- When the coalition has no state, the local steps cache the hashes of the live operators'
held copies and preserve the stream cache. -/
private theorem openLocals_facts_on (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (D : Coalition C) (store : List (List Bit) → P → P)
    (st : C.Party → Option (ExecState C P)) (corrupt : ∀ i ∈ D.1, st i = none) (w : World hs C)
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
  by_cases hi : i ∈ D.1
  · rw [ite_eq_left hi] at hz'
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨⟨le_rfl, rfl⟩, fun _ => rfl, fun x h => by rw [corrupt i hi] at h; cases h⟩
  rw [ite_eq_right hi] at hz'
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

/-- An abort frame stops its receiver. Surviving operators test received copies against cached
hashes, and the hash cache grows while the stream cache stays fixed. -/
private theorem openRest_facts_on (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (D : Coalition C) (net₀ : NetAdversary hs C E)
    (store : List (List Bit) → P → P) (state : net₀.State)
    (st : C.Party → Option (ExecState C P)) (corrupt : ∀ i ∈ D.1, st i = none)
    (rs : C.Party → Option (List Seed)) (w : World hs C)
    (z : ((liftNet net₀).State × (C.Party → Option (ExecState C P))) × World hs C)
    (hz : z ∈ support ((roundRest D (liftNet net₀) (openLoc K (hiddenHash real D) none)
      (openOutOf (E := E) K none) (openPost K (hiddenHash real D) none store) state st rs).run w)) :
    (w ≤ z.2 ∧ z.2.2 = w.2) ∧
      ((∀ i, i ∉ D.1 → rs i = none) ∧ z.1.2 = (fun _ => none) ∨
        ∃ sent : C.Party → C.Party → Option (Msg E), ∀ j,
          (z.1.2 j = none ∨ ∃ x copy, st j = some x ∧ z.1.2 j = some (openState x store copy)) ∧
          ((C.parties.any fun k => Msg.isAbort (openInbox real K D store st rs sent j k)) = true →
            z.1.2 j = none) ∧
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
      ((C.parties.any fun k => Msg.isAbort (openInbox real K D store st rs y.1.2 j k)) = true →
        o = none) ∧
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
    (fun j o W W' hq hle => ⟨hq.1, hq.2.1, fun x r hx hr ab => by
      obtain ⟨cds, h1, h2⟩ := hq.2.2 x r hx hr ab
      exact ⟨cds, h1.mono hle.1, h2⟩⟩) _ (fun j w' z' hz' => ?_) y.2 os hos
  · exact ⟨⟨hy'.1.trans fin.1.1, fin.1.2.trans hy'.2⟩, Or.inr ⟨y.1.2, fin.2⟩⟩
  unfold roundFinish at hz'
  cases hr : rs j with
  | none =>
    simp only [hr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun _ => rfl, fun x r _ h => nomatch h⟩
  | some r =>
    by_cases hj : j ∈ D.1
    · simp only [hr, ite_eq_left hj, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun _ => rfl, fun x r' hx _ _ => by
        rw [corrupt j hj] at hx; cases hx⟩
    simp only [hr, ite_eq_right hj] at hz'
    split_ifs at hz' with ab
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun _ => rfl,
        fun x r' _ _ h => (Bool.false_ne_true (h.symm.trans ab)).elim⟩
    cases hx : st j with
    | none =>
      simp only [cutRound, hx, worldRoles, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨⟨le_rfl, rfl⟩, Or.inl rfl, fun _ => rfl, fun x r' h => nomatch h⟩
    | some x =>
      rw [cutRound_post _ _ _ hx] at hz'
      simp only [worldRoles] at hz'
      rw [openPost_eq, simulateQ_map, StateT.run_map, support_map] at hz'
      obtain ⟨p, hp, rfl⟩ := hz'
      obtain ⟨same, settled⟩ := cachedRun_receivedComp real copies _ _ _ w' p hp
      refine ⟨⟨run_support_le _ w' p hp, same⟩, ?_, fun h => absurd h ab, fun x' r' hx' _ _ => ?_⟩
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

/-! ## The test of the hashes with a coalition -/

section Test

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An honest operator with no result of its local steps sends the abort frame. -/
private theorem openInbox_dead {D : Coalition C} {store : List (List Bit) → P → P}
    {st : C.Party → Option (ExecState C P)} {rs : C.Party → Option (List Seed)}
    {sent : C.Party → C.Party → Option (Msg E)} {j k : C.Party} (hk : k ∉ D.1)
    (hr : rs k = none) : openInbox real K D store st rs sent j k = some .abort := by
  simp [openInbox, roundInbox, hk, hr, roundStep, Step.delivered]

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- An operator receives the copy of a term that it lacks from the outbox of the owner. -/
private theorem openCopy_owner (j : C.Party) (v : Shares C Bit) (count : ℕ) (inbox : Mail C E)
    (T : C.Term) (hjT : j ∉ C.holders T) (V : Shares C Bit) (ds : List Seed)
    (hin : inbox (K.owner T) = openOut K (K.owner T) V count ds j) (g : ℕ) (hg : g < count) :
    openCopy K j v count inbox T g = V T g := by
  unfold openCopy
  rw [ite_eq_right hjT]
  have ne : K.owner T ≠ j := fun e => hjT (e ▸ K.owner_held T)
  simp only
  rw [hin]
  unfold openOut
  rw [ite_eq_right (Ne.symm ne)]
  simp only [Msg.part, List.getElem?_cons_zero, Msg.bitAt]
  exact getD_flatMap_vector V count hg _
    (by exact List.mem_filter.2 ⟨mem_terms T, decide_eq_true ⟨hjT, rfl⟩⟩)

/-- With no collision of the copy hash, a passed test of `open` gives the copy of each holder of a
term that sends the hash of its copy and is not the owner. -/
private theorem openCopy_of_ok (j : C.Party) (inbox : Mail C E) (V : C.Party → Shares C Bit)
    (v : Shares C Bit) (count : ℕ) (W : World hs C) (noCol : NoCopyCollision real W)
    (T : C.Term) (hjT : j ∉ C.holders T) (h : C.Party) (hhT : h ∈ C.holders T)
    (hne : h ≠ K.owner T)
    (hin : inbox h = openOut K h (V h) count (heldDigests real K W h (V h) count) j)
    (held : Settled W (heldComp real K h (V h) count) (heldDigests real K W h (V h) count))
    (received : Settled W (receivedComp real j (openCopy K j v count inbox) count)
      (receivedDigests real W j (openCopy K j v count inbox) count))
    (ok : openOk K j inbox (receivedDigests real W j (openCopy K j v count inbox) count)) :
    vector count (openCopy K j v count inbox T) = vector count (V h T) := by
  have ne : h ≠ j := fun e => hjT (e ▸ hhT)
  have e := ok T hjT h hhT hne
  simp only at e
  rw [hin] at e
  unfold openOut at e
  rw [ite_eq_right (Ne.symm ne)] at e
  simp only [Msg.part, List.getElem?_cons_succ, List.getElem?_cons_zero, Msg.hashesOf] at e
  unfold heldDigests receivedDigests at e
  rw [filterMap_zip_map (fun T' => decide (j ∉ C.holders T' ∧ h ∈ C.holders T' ∧ K.owner T' ≠ h))
      _ _ (fun a d => by
        by_cases hp : j ∉ C.holders a ∧ h ∈ C.holders a ∧ K.owner a ≠ h <;> simp [hp]),
    List.getElem?_map, getElem?_filter_idxOf ?_ ?_, Option.map_some,
    lookup_zip_map _ _ (mem_terms T), ite_eq_left ⟨hhT, Ne.symm hne⟩, ite_eq_right hjT] at e
  rotate_left
  · exact fun a => decide_eq_decide.2 Iff.rfl
  · exact List.mem_filter.2 ⟨mem_terms T, decide_eq_true ⟨hjT, hhT, Ne.symm hne⟩⟩
  have hH := (Settled.mapM_inv zeroSeed C.terms held).1 T (mem_terms T)
  have hR := (Settled.mapM_inv zeroSeed C.terms received).1 T (mem_terms T)
  rw [ite_eq_left ⟨hhT, Ne.symm hne⟩] at hH
  rw [ite_eq_right hjT] at hR
  rw [Option.some.inj e] at hH
  exact noCol _ _ _ (by simp [vector]) hR hH

end Test

/-! ## The step -/

section Step

variable [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) (mode : ReshareMode)

/-- The correctness step of `open` up to a collision of the copy hash, with no error. The premise
`copies` says that each result of the copy hash is cached after the call. -/
theorem correctStepUpTo_open (copies : ∀ x, Settles (Dkg.liftStreams (C := C) (real.copy x)))
    (Bounded : NetAdversary (StreamWorld hs C) C E → Prop) (err : Sym → Instr P → ℝ≥0∞)
    (store : List (List Bit) → P → P) :
    CorrectStepUpTo real K mode Bounded err (.open store : Instr P) := by
  intro R _ s s' pre next _ hsym net hnet _ (c : Cut C P (World hs C) net.State) inv fuel hfuel
  obtain ⟨⟨cR, s₀, hs₀, rel⟩, facts⟩ := inv
  obtain rfl : s₀ = s := Option.some.inj (hs₀.symm.trans hsym)
  have hn : s₀.stage = .checked ∧
      ({ s₀ with stage := .idle, blocks := [], layers := 0, batches := s₀.batches + 1 } : Sym) =
        s' := by
    simpa [Instr.next] using next
  obtain ⟨hst, rfl⟩ := hn
  have one : 1 ≤ fuel := by simpa [Instr.rounds] using hfuel
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
  rw [phase_oneRound_on R.D net k _ (openLoc K (hiddenHash real R.D) none)
      (openOutOf (E := E) K none) (openPost K (hiddenHash real R.D) none store) c
      (fun i x hx => exec_open' K (hiddenHash real R.D) mode none store x)]
  refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => not_not.2 ?_)
    (by simp)
  intro noCol
  obtain ⟨net₀, rfl⟩ := hnet
  unfold roundForm at hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨a, ha, hz⟩ := hz
  have corrupt : ∀ i ∈ R.D.1, c.1.2 i = none := fun i hi => (rel.corrupt i hi).1
  obtain ⟨⟨growA, _⟩, locs⟩ :=
    openLocals_facts_on real K copies R.D store c.1.2 corrupt c.2 a ha
  obtain ⟨⟨growZ, _⟩, rest⟩ :=
    openRest_facts_on real K copies R.D net₀ store c.1.1 c.1.2 corrupt a.1 a.2 z hz
  have hw : c.2 ≤ z.2 := growA.trans growZ
  have facts' := facts (NoCopyCollision.mono real noCol hw)
  obtain ⟨cs, hcs, good⟩ := rel.correct
  have settled : Settled z.2 (R.clear real (pre ++ [Instr.open store])) (openClear store cs) := by
    rw [Run.clear_append]
    exact (hcs.mono hw).bind (by rw [clearStep_open_eq]; exact Settled.of_pure _ _)
  intro cs' hcs' i a' ha'
  obtain rfl := Settled.unique hcs' settled
  rcases rest with ⟨_, e⟩ | ⟨sent, hj⟩
  · rw [e] at ha'
    cases ha'
  set inbox := openInbox real K R.D store c.1.2 a.1 sent
  obtain ⟨x, hx⟩ : ∃ x, c.1.2 i = some x := by
    rcases (hj i).1 with e | ⟨x, copy, hx, _⟩
    · rw [e] at ha'
      cases ha'
    · exact ⟨x, hx⟩
  have ab : (C.parties.any fun k => Msg.isAbort (inbox i k)) = false := by
    by_contra h'
    rw [(hj i).2.1 (by simpa using h')] at ha'
    cases ha'
  have live : AllLive R.D c.1.2 := by
    intro l hl
    by_contra hnl
    have hnone : c.1.2 l = none := Option.not_isSome_iff_eq_none.1 hnl
    have abort : (C.parties.any fun k => Msg.isAbort (inbox i k)) = true :=
      List.any_eq_true.2 ⟨l, by simp [Committee.parties], by
        rw [show inbox i l = _ from openInbox_dead real K hl ((locs l).1 hnone)]
        rfl⟩
    rw [ab] at abort
    cases abort
  obtain ⟨hf, hpub⟩ := facts' cs hcs i x hx
  obtain ⟨st₀, clean₀, hz₀, correct₀⟩ := rel.cleanChecked hst live
  obtain ⟨hcirc, -, -⟩ := good hf
  have outputs : ∀ g, total R.D c.1.2 (fun a T => a.pending.1 T g) = cs.pending.1.getD g 0 :=
    fun g => (total_withRun R.D live hz₀ _ fun _ _ => rfl).trans
      ((correct₀ cs hcs hf clean₀).2.1 (Or.inr (Or.inr hst)) g)
  let V : C.Party → Shares C Bit := fun h => ((c.1.2 h).map (·.pending.1)).getD 0
  have hV : ∀ h y, c.1.2 h = some y → V h = y.pending.1 := fun h y hy => by simp [V, hy]
  set count := s₀.pendingWidth
  have sched := rel.scheduleL
  have selfOf : ∀ h y, c.1.2 h = some y → y.ctx.self = h := fun h y hy => by
    rw [(sched h y hy).1]
    rfl
  have cntOf : ∀ h y, c.1.2 h = some y → y.pending.2 = count := fun h y hy =>
    (sched h y hy).2.2.2.2.2.1
  have heldOf : ∀ h y, c.1.2 h = some y → ∃ ds, a.1 h = some ds ∧
      ds = heldDigests real K z.2 h (V h) count ∧
      Settled z.2 (heldComp real K h (V h) count) (heldDigests real K z.2 h (V h) count) := by
    intro h y hy
    obtain ⟨ds, hds, hS⟩ := (locs h).2 y hy
    have hS' := hS.mono growZ
    rw [selfOf h y hy, cntOf h y hy, ← hV h y hy] at hS'
    have eq := (Settled.mapM_inv zeroSeed C.terms hS').2
    refine ⟨ds, hds, eq, ?_⟩
    rw [eq] at hS'
    exact hS'
  have hin : ∀ h, h ∉ R.D.1 → h ≠ i →
      inbox i h = openOut K h (V h) count (heldDigests real K z.2 h (V h) count) i := by
    intro h hh _
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (live h hh)
    obtain ⟨ds, hds, eq, _⟩ := heldOf h y hy
    rw [show inbox i h = _ from openInbox_honest real K hh hy hds, selfOf h y hy, cntOf h y hy,
      ← hV h y hy, eq]
  obtain ⟨ds_i, hds_i, _⟩ := (locs i).2 x hx
  obtain ⟨cds, hcds, e⟩ := (hj i).2.2 x ds_i hx hds_i ab
  rw [selfOf i x hx, cntOf i x hx] at e hcds
  have cdsEq := (Settled.mapM_inv zeroSeed C.terms hcds).2
  rw [ha'] at e
  split_ifs at e with okc
  obtain rfl := Option.some.inj e
  rw [cdsEq] at okc hcds
  have eqClear : openClear store cs = ⟨[], [], [], 0, ([], []),
      store (parts (cs.circuits.map (·.outputs.length)) fun g => cs.pending.1.getD g 0) cs.pub,
      cs.openings ++ [cs.pending], false⟩ := by
    simp [openClear, hf]
  rw [eqClear]
  refine ⟨rfl, ?_⟩
  show store _ x.pub = store _ cs.pub
  rw [hpub, (sched i x hx).circuits, hcirc]
  congr 1
  refine parts_congr _ fun g hg => ?_
  have hg' : g < count := by
    have e : count = (circuitOutputs s₀.circuits).length := by
      simp [count, Sym.pendingWidth, hst]
    rw [e, length_circuitOutputs]
    exact hg
  rw [← outputs g]
  unfold total
  refine Finset.sum_congr rfl fun T _ => ?_
  obtain ⟨l, hs⟩ := supplier_some R.D T
  have hl : l ∉ R.D.1 := supplier_honest hs
  have hlT := supplier_holds hs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (live l hl)
  rw [hs, Option.bind_some, hy]
  simp only [Option.map_some, Option.getD_some]
  have sameAt : ∀ h y', c.1.2 h = some y' → h ∈ C.holders T → y'.pending.1 T = y.pending.1 T := by
    intro h y' hy' hh
    obtain ⟨a₀, r, ha₀, rfl⟩ := hz₀ h y' hy'
    obtain ⟨b₀, r', hb₀, rfl⟩ := hz₀ l y hy
    exact (clean₀.2.2.1 h l a₀ b₀ ha₀ hb₀ T hh hlT).2.2.1
  by_cases hiT : i ∈ C.holders T
  · simp only [openCopy, ite_eq_left hiT]
    exact congrFun (sameAt i x hx hiT) g
  by_cases ho : K.owner T ∈ R.D.1
  · obtain ⟨h, hh, hhT⟩ := exists_honest_holder R.D T
    have hne : h ≠ K.owner T := fun e => hh (e ▸ ho)
    obtain ⟨yh, hyh⟩ := Option.isSome_iff_exists.1 (live h hh)
    obtain ⟨_, _, _, hheld⟩ := heldOf h yh hyh
    have vec := openCopy_of_ok real K i (inbox i) V x.pending.1 count z.2 noCol T hiT h hhT hne
      (hin h hh fun e => hiT (e ▸ hhT)) hheld hcds okc
    have bit := congrArg (fun l => l.getD g 0) vec
    simp only [vector, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg',
      Option.map_some, Option.getD_some] at bit
    rw [bit, hV h yh hyh]
    exact congrFun (sameAt h yh hyh hhT) g
  · obtain ⟨yo, hyo⟩ := Option.isSome_iff_exists.1 (live (K.owner T) ho)
    rw [openCopy_owner K i x.pending.1 count (inbox i) T hiT (V (K.owner T)) _
      (hin _ ho fun e => hiT (e ▸ K.owner_held T)) g hg', hV _ yo hyo]
    exact congrFun (sameAt _ yo hyo (K.owner_held T)) g

end Step

end ThresholdLeanXmss.Mpc

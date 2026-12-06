module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.FrontCoin
public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckBackRel

/-!
# The completeness invariant after the front of the tail in an honest run

After a live head, each cut after the front has the completeness invariant after `check` for the
states after `check`.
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
  {C : Committee} {E : Type} [Field E] [Algebra Bit E] (real : Hash C (OracleComp (unifSpec + hs)))
  (K : Constants C E) {P : Type}

omit [Field E] [Algebra Bit E] in
/-- A phase of the proof world only grows the world. -/
private theorem executePhase_world_le {α : Type} (D : Coalition C)
    (net : NetAdversary (StreamWorld hs C) C E) (k : ℕ) (state : net.State)
    (prog : C.Party → PartyM (StreamWorld hs C) C E RealSpec α) (w : World hs C)
    (z : (net.State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support ((executePhase worldRoles D net k state prog).run w)) : w ≤ z.2 := by
  rw [← publicRoles_through, ← ThresholdLeanXmss.Dkg.simulateQ_executePhase] at hz
  exact run_support_le _ w z hz

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] [Field E] [Algebra Bit E] in
/-- A fold of steps that each grow the world grows the world. -/
private theorem foldlM_world_le {α : Type} (f : ℕ → α × World hs C → ProbComp (α × World hs C))
    (hf : ∀ j x y, y ∈ support (f j x) → x.2 ≤ y.2) :
    ∀ (l : List ℕ) (x y : α × World hs C), y ∈ support (l.foldlM (fun c j => f j c) x) →
      x.2 ≤ y.2
  | [], x, y, h => by
    simp only [List.foldlM_nil, support_pure, Set.mem_singleton_iff] at h
    rw [h]
  | j :: l, x, y, h => by
    simp only [List.foldlM_cons, support_bind, Set.mem_iUnion] at h
    obtain ⟨x', hx', hy⟩ := h
    exact (hf j x x' hx').trans (foldlM_world_le f hf l x' y hy)

/-- The head up to a halving step grows the world. -/
private theorem halvingPrefix_world_le (R : Run C P) (N j : ℕ)
    (c : Cut C P (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (z : HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (hz : z ∈ support (halvingPrefix real K R N j c)) : c.2 ≤ z.2 := by
  unfold halvingPrefix slicePrefix at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨x, ⟨c₀, h₀, hx⟩, hz⟩ := hz
  have l₀ := executePhase_world_le R.D _ _ _ _ _ c₀ h₀
  have l₂ := foldlM_world_le _ (fun j x y hy => executePhase_world_le R.D _ _ _ _ _ y hy) _ c₀ x hx
  have l₃ := foldlM_world_le _ (fun j x y hy => executePhase_world_le R.D _ _ _ _ _ y hy) _ _ z hz
  exact l₀.trans (l₂.trans l₃)

/-- From clean head entries, the last reshare preserves those entries and the masks. Holders
agree on their copies of the result, and added cells precede the next challenge label. -/
private theorem frontReshare_entries (seeds : C.Term → Seed) (ρ : ℕ) (ent : C.Party → HeadEntry C P E)
    (self : ∀ i, (ent i).1.ctx.self = i)
    (keys : ∀ i T, i ∈ C.holders T → (ent i).1.ctx.prss.term T = seeds T)
    (label : ∀ i, (ent i).2.2.label = ρ)
    (h : HeadCut C P E (World hs C) (liftNet (honestNet : NetAdversary hs C E)).State)
    (hh : ∀ i, h.1.2 i = some (ent i))
    (x : ((liftNet (honestNet : NetAdversary hs C E)).State × (C.Party → Option
      (HeadEntry C P E × (Shares C E × Shares C E) × RunState C))) × World hs C)
    (hx : x ∈ support (cutPhase noCoalition (liftNet honestNet) 1
      (frontReshareAt (hiddenHash real noCoalition) K) h)) :
    (h.2 ≤ x.2 ∧ ∀ v, (x.2.2 v).isSome → (h.2.2 v).isSome ∨ v.2.1 < ρ + 2) ∧
    ∃ w p : C.Party → Shares C E, (∀ j, x.1.2 j = some (ent j, (w j, p j),
      reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j)
        ({ (ent j).2.2 with label := (ent j).2.2.label + 1 } : RunState C))) ∧
      ∀ T i k, i ∈ C.holders T → k ∈ C.holders T → ∀ g, p i T g = p k T g := by
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  have grow : h.2 ≤ x.2 ∧ ∀ v, (x.2.2 v).isSome → (h.2.2 v).isSome ∨ v.2.1 < ρ + 2 := by
    refine cutPhase_oneRound_world (ρ := PrssOutput C E × PrssOutput C E) noCoalition
      (frontLoc (hiddenHash real noCoalition) K) (frontOut (hiddenHash real noCoalition) K)
      (frontPost (hiddenHash real noCoalition) K)
      (fun w w' => w ≤ w' ∧ ∀ v, (w'.2 v).isSome → (w.2 v).isSome ∨ v.2.1 < ρ + 2)
      (fun w => ⟨le_rfl, fun _ h => Or.inl h⟩)
      (fun a b c h1 h2 => ⟨h1.1.trans h2.1, fun v hv => (h2.2 v hv).elim (h1.2 v) Or.inr⟩)
      (liftNet honestNet) 0 _ h x (fun e => frontReshareAt_eq _ K e)
      (fun state sent w y hy => by
        rw [← honestNet_world state sent w y hy]
        exact ⟨le_rfl, fun _ h => Or.inl h⟩)
      (fun i e he w q hq => ?_)
      (fun _ _ _ _ _ w q hq => by
        unfold frontPost at hq
        rw [← world_eq_of_mem_support_pure w _ q hq]
        exact ⟨le_rfl, fun _ h => Or.inl h⟩) hx
    obtain rfl : e = ent i := Option.some.inj (he.symm.trans (hh i))
    unfold frontLoc at hq
    simp only [simulateQ_bind, simulateQ_map, StateT.run_bind, StateT.run_map, support_bind,
      support_map, Set.mem_iUnion, Set.mem_image] at hq
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := hq
    have g₁ := checkDraws_grow real K _ 1 2 _ w q₁ hq₁
    have g₂ := checkDraws_grow real K _ 0 2 _ q₁.2 q₂ hq₂
    rw [label i] at g₁ g₂
    refine ⟨g₁.1.trans g₂.1, fun v hv => ?_⟩
    rcases g₂.2 v hv with h₂ | h₂
    · rcases g₁.2 v h₂ with h₁ | h₁
      · exact Or.inl h₁
      · exact Or.inr (by omega)
    · exact Or.inr (by omega)
  obtain ⟨-, rs, sent, -, locs, each⟩ := cutPhase_oneRound_facts noCoalition
    (frontLoc (hiddenHash real noCoalition) K) (frontOut (hiddenHash real noCoalition) K)
    (frontPost (hiddenHash real noCoalition) K) honest (liftNet honestNet) 0 _
    (fun x => frontReshareAt_eq _ K x) h x hx
  have draws : ∀ i, ∃ w r, rs i = some (w, r) ∧
      Settled x.2 (checkDraws (hiddenHash real noCoalition) K (ent i).1.ctx 0 2
        ((ent i).2.2.label + 1)) r := by
    intro i
    obtain ⟨p, hp, reached⟩ := locs i (ent i) (hh i)
    have st := reached.settled (by
      unfold frontLoc
      refine allQueriesSatisfy_bind (cachedOnly_checkDraws real K _ _ _ _) fun _ => ?_
      rw [map_eq_bind_pure_comp]
      exact allQueriesSatisfy_bind (cachedOnly_checkDraws real K _ _ _ _) fun _ =>
        allQueriesSatisfy_pure _ _)
    unfold frontLoc at st
    obtain ⟨w, -, rest⟩ := Settled.bind_inv st
    rw [map_eq_bind_pure_comp] at rest
    obtain ⟨r, hr, last⟩ := Settled.bind_inv rest
    simp only [Function.comp_apply] at last
    obtain rfl := Settled.unique last (Settled.of_pure _ _)
    exact ⟨w, r, hp, hr⟩
  choose wd rd hrs hrd using draws
  let inbox : C.Party → Mail C E := fun i => entryInbox noCoalition
    (frontLoc (hiddenHash real noCoalition) K) (frontOut (hiddenHash real noCoalition) K)
    (frontPost (hiddenHash real noCoalition) K) h.1.2 rs sent i
  have inH : ∀ i j, j ≠ i → inbox i j = reshareOut (hiddenHash real noCoalition) K
      (ent j).1.ctx (frontValues K (ent j) (wd j).1) 2 (rd j) i := fun i j _ => by
    dsimp only [inbox]
    rw [entryInbox_live noCoalition _ _ _ (honest j) (hh j) (hrs j)]
    rfl
  let p : C.Party → Shares C E := fun i => reshareZ (hiddenHash real noCoalition) K (ent i).1.ctx
    (frontValues K (ent i) (wd i).1) 2 (rd i) (inbox i)
  have xent : ∀ j, x.1.2 j = some (ent j, ((wd j).1, p j),
      reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j)
        ({ (ent j).2.2 with label := (ent j).2.2.label + 1 } : RunState C)) := by
    intro j
    have noAbort : (C.parties.any fun l => Msg.isAbort (inbox j l)) = false := by
      simp only [List.any_eq_false]
      intro l _
      dsimp only [inbox]
      rw [entryInbox_live noCoalition _ _ _ (honest l) (hh l) (hrs l)]
      unfold frontOut reshareOut
      split_ifs <;> simp [Msg.isAbort, elementCodec]
    have reached := (each j).2 _ _ (hh j) (hrs j) noAbort
    unfold frontPost at reached
    exact reached.eq_of_settled (Settled.of_pure _ _)
  have terms : ∀ T i j, i ∈ C.holders T → j ∈ C.holders T → ∀ g < 2,
      (rd i).1 T g = (rd j).1 T g := by
    intro T i j hi hj g _
    have hi' : (ent i).1.ctx.self ∈ C.holders T := (self i).symm ▸ hi
    have hj' : (ent j).1.ctx.self ∈ C.holders T := (self j).symm ▸ hj
    rw [checkDraws_term K _ _ _ _ _ _ _ (hrd i) T hi', checkDraws_term K _ _ _ _ _ _ _
      (hrd j) T hj', keys i T hi, keys j T hj, label i, label j]
  refine ⟨grow, fun j => (wd j).1, p, xent, fun T i k hi hk g => ?_⟩
  exact reshareZ_same (hiddenHash real noCoalition) K (fun i => (ent i).1.ctx)
    (fun i => frontValues K (ent i) (wd i).1) 2 rd inbox self inH terms T i k hi hk g

/-- After a live head, the front of the check establishes the completeness invariant for the
states after the check. A proper check has a nonempty tuple batch. -/
private theorem frontReady [CharP E 2] : FrontReady E real K P := by
  intro R proper empty s pre isPrefix symPre stage h hh f hf
  refine ⟨?_, fun _ zero => absurd zero (check_counts R proper pre s isPrefix symPre stage).1⟩
  obtain ⟨c, e, ⟨inv, hc, clean⟩, reach, fresh, ent, hent, he, cl⟩ := hh
  obtain ⟨self, keys, -, label, tag, agree, -⟩ := cl
  have honest : ∀ i : C.Party, i ∉ (noCoalition (C := C)).1 := fun i => by simp [noCoalition]
  set ρ := R.label pre + 1 + 2 * sliceBits + 2 * (halvings s.tupleBits - sliceBits) with hρ
  have le₀ : c.2 ≤ h.2 := halvingPrefix_world_le real K R _ _ c h reach
  rw [empty] at hf
  rw [support_eq_of_evalDistEq (frontPhase_eq (hiddenHash real noCoalition) K s.tupleBits
    noCoalition (liftNet honestNet) h)] at hf
  simp only [support_bind, Set.mem_iUnion] at hf
  obtain ⟨x, hx, hf⟩ := hf
  obtain ⟨⟨le₁, grow₁⟩, w, p, xent, pAgree⟩ :=
    frontReshare_entries real K R.dealing.seed ρ ent self keys label h hent x hx
  have xuniq : ∀ j y, x.1.2 j = some y → y = (ent j, (w j, p j),
      reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j)
        ({ (ent j).2.2 with label := (ent j).2.2.label + 1 } : RunState C)) := fun j y hy =>
    Option.some.inj (hy.symm.trans (xent j))
  obtain ⟨grow₂, -, hfent⟩ := coinRound_value real K 1 0
    (fun y : HeadEntry C P E × (Shares C E × Shares C E) × RunState C => y.1.1.ctx)
    (fun y => y.2.2.label)
    (fun y τ => some (y.1, ((conv K y.1.1.ctx y.2.1.1 0, conv K y.1.1.ctx y.2.1.1 1,
      conv K y.1.1.ctx y.2.1.2 0, conv K y.1.1.ctx y.2.1.2 1), τ),
      ({ y.2.2 with label := y.2.2.label + 1 } : RunState C)))
    (frontCoinAt (hiddenHash real noCoalition) K s.tupleBits)
    (frontCoinAt_eq (hiddenHash real noCoalition) K s.tupleBits) x f hf (fun j => ⟨_, xent j⟩)
    (fun j y hy => by rw [xuniq j y hy]; exact self j) (ρ + 2)
    (fun j y hy => by
      rw [xuniq j y hy]
      show (ent j).2.2.label + 1 + 1 = ρ + 2
      rw [label j]) R.dealing.seed
    (fun j y T hy hT => by rw [xuniq j y hy]; exact keys j T hT)
  let run₀ : C.Party → RunState C := fun j =>
    reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j)
      ({ (ent j).2.2 with label := (ent j).2.2.label + 1 } : RunState C)
  let run : C.Party → RunState C := fun j => { run₀ j with label := (run₀ j).label + 1 }
  have st : ∀ i, (f.1.2 i).map frontState = some { e i with run := run i } := by
    intro i
    rw [hfent i _ (xent i), Option.map_some]
    show some { (ent i).1 with run := run i } = _
    rw [he i]
  obtain ⟨-, s₀, hs₀, sched, -, cs, hcs, good⟩ := inv
  obtain rfl : s = s₀ := Option.some.inj (symPre.symm.trans hs₀)
  have half : sliceBits ≤ halvings s.tupleBits := Nat.le_add_right _ _
  have labelAfter : R.label (pre ++ [.check]) = ρ + 3 := by
    have total : R.label (pre ++ [.check]) = R.label pre + (2 * halvings s.tupleBits + 4) := by
      simp [Run.label, Program.labels, sumFrom_append_single _ symPre, Instr.labels, add_assoc]
    rw [total, hρ]
    omega
  have hz : ∀ i a, (f.1.2 i).map frontState = some a →
      ∃ a₀ r, c.1.2 i = some a₀ ∧ a = { a₀ with run := r } := fun i a ha =>
    ⟨e i, run i, hc i, (Option.some.inj ((st i).symm.trans ha)).symm⟩
  refine ⟨fun i hi => absurd hi (by rw [empty]; exact honest i), { s with stage := .checked },
    symFrom_append_single symPre (by simp [Instr.next, stage]), fun j a ha => ?_, ?_, cs, ?_,
    fun hfail => ?_⟩
  · obtain rfl := Option.some.inj ((st j).symm.trans ha)
    refine (sched j (e j) (hc j)).check stage (run j) ?_ ?_
    · show (ent j).2.2.label + 1 + 1 + 1 = _
      rw [labelAfter, label j]
    · show (ent j).2.2.tag = (e j).run.tag
      rw [tag j, he j]
  · rw [labelAfter]
    have mid : FreshFrom R (ρ + 2) x.2 := freshFrom_of_grow fresh (by omega) grow₁
    exact freshFrom_of_grow mid (by omega) fun v hv => (grow₂.2 v hv).imp_right fun h => by omega
  · rw [Run.clearReal_append]
    exact (hcs.mono (le₀.trans (le₁.trans grow₂.1))).bind
      (by rw [clearStep_check]; exact Settled.of_pure _ _)
  obtain ⟨cleanOld, circuits, correct, pub⟩ := good hfail
  have live : AllLive R.D (fun i => (f.1.2 i).map frontState) := fun i _ => by simp only [st i, Option.isSome_some]
  have cleanNew : Clean R.D (fun i => (f.1.2 i).map frontState) := by
    refine ⟨live, fun T => ?_, fun i j a b ha hb T hi hj => ?_, fun k g => ?_⟩
    · obtain ⟨i, hi⟩ := supplier_some R.D T
      simp only [hi, Option.bind_some, st i, Option.isSome_some]
    · obtain rfl := Option.some.inj ((st i).symm.trans ha)
      obtain rfl := Option.some.inj ((st j).symm.trans hb)
      refine (cleanOld.2.2.1 i j (e i) (e j) (hc i) (hc j) T hi hj).withRun ?_
      show (reshareRun (hiddenHash real noCoalition) K (ent i).1.ctx 2 (p i) _).history T =
        (reshareRun (hiddenHash real noCoalition) K (ent j).1.ctx 2 (p j) _).history T
      simp only [reshareRun, self, hi, hj, ite_true, agree T i j hi hj]
      congr 1
      refine List.flatMap_congr fun g _ => ?_
      simp only [Function.comp_apply]
      rw [pAgree T i j hi hj g]
    · rw [deviation_withRun R.D live hz k g]
      exact cleanOld.2.2.2 k g
  refine ⟨cleanNew, circuits, ?_, fun j a ha => ?_⟩
  · exact Correct.withRun R.D hz (fun _ => cleanOld)
      (s := s) (s' := { s with stage := .checked }) rfl (fun _ => Or.inr (Or.inl stage)) correct
  · obtain rfl := Option.some.inj ((st j).symm.trans ha)
    exact pub j (e j) (hc j)

open EthLib.Cryptography.HashSig (HashSpec) in
/-- The completeness of the real run of `romHash`,. -/
theorem Run.complete_romHash {C : Committee} {E P : Type} [Field E] [Algebra Bit E]
    [CharP E 2] [Fintype E] (K : Constants C E) (aes : Aes) (mode : ReshareMode) (R : Run C P)
    (proper : R.Proper) (empty : R.D = noCoalition) :
    (R.completeFrame (romHash C aes) (E := E)).Keeps (hiddenHash (romHash C aes) R.D) K mode
      Sym.start [] R.program
      (Program.sumFrom (fun s i => i.completeError (fun s => Instr.abortError (P := P) E s .check) s)
        Sym.start R.program) :=
  Run.complete_romHash_of_ready K aes mode (frontReady (romHash C aes) K) R proper empty

end ThresholdLeanXmss.Mpc

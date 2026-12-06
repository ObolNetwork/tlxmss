module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckHead
public import ThresholdLeanXmssDkg.Proofs.Mpc.HonestExecution.Complete

/-!
# Reachable outcomes of an honest round

Each surviving honest operator runs its final step on the inbox formed from the senders'
outboxes. The phase preserves world relations respected by its local steps and adversary.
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
  {C : Committee} {E : Type}

/-- The computation `oa` gives `a` from a world above `w₀`, and its last world is below `W`. -/
def ReachedFrom {α : Type} (w₀ : World hs C) (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (a : α) (W : World hs C) : Prop :=
  ∃ W₀ W₁, w₀ ≤ W₀ ∧ W₁ ≤ W ∧ (a, W₁) ∈ support ((simulateQ worldImpl oa).run W₀)

private theorem ReachedFrom.mono {α : Type} {w₀ w₀' W W' : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (h : ReachedFrom w₀' oa a W)
    (base : w₀ ≤ w₀') (le : W ≤ W') : ReachedFrom w₀ oa a W' := by
  obtain ⟨W₀, W₁, h₀, h₁, hs⟩ := h
  exact ⟨W₀, W₁, base.trans h₀, h₁.trans le, hs⟩

/-- A computation that reads only cached values in `w₀` gives its cached result. -/
theorem ReachedFrom.eq_of_settled {α : Type} {w₀ W : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a a' : α} (h : ReachedFrom w₀ oa a W)
    (settled : Settled w₀ oa a') : a = a' := by
  obtain ⟨W₀, W₁, h₀, _, hs⟩ := h
  have e := Settled.mono settled h₀
  unfold Settled at e
  rw [e, support_pure, Set.mem_singleton_iff] at hs
  exact congrArg Prod.fst hs

/-- One call to a cached oracle has the same result from each larger world than its last world. -/
private theorem worldImpl_cached_right {t : (unifSpec + StreamWorld hs C).Domain} (ht : t.isRight = true)
    {w : World hs C} {p : (unifSpec + StreamWorld hs C).Range t × World hs C}
    (h : p ∈ support ((worldImpl t).run w)) (w' : World hs C) (le : p.2 ≤ w') :
    (worldImpl t).run w' = pure (p.1, w') := by
  rcases t with n | x | x
  · cases ht
  · have e : ∀ w₀ : World hs C, (worldImpl (C := C) (.inr (.inl x))).run w₀ =
        (fun r => (r.1, (r.2, w₀.2))) <$> (hs.randomOracle x).run w₀.1 := fun _ => rfl
    have cached : p.2.1 x = some p.1 := by
      rw [e] at h
      cases hc : w.1 x with
      | none =>
        rw [QueryImpl.withCaching_run_none _ hc] at h
        simp only [support_map, Set.mem_image] at h
        obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
        exact QueryCache.cacheQuery_self _ _ _
      | some v =>
        rw [QueryImpl.withCaching_run_some _ hc] at h
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
        subst h
        exact hc
    rw [e, QueryImpl.withCaching_run_some _ (le.1 cached), map_pure]
  · have e : ∀ w₀ : World hs C, (worldImpl (hs := hs) (.inr (.inr x))).run w₀ =
        (fun r => (r.1, (w₀.1, r.2))) <$> ((StreamInput C →ₒ Bit).randomOracle x).run w₀.2 :=
      fun _ => rfl
    have cached : p.2.2 x = some p.1 := by
      rw [e] at h
      cases hc : w.2 x with
      | none =>
        rw [QueryImpl.withCaching_run_none _ hc] at h
        simp only [support_map, Set.mem_image] at h
        obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
        exact QueryCache.cacheQuery_self _ _ _
      | some v =>
        rw [QueryImpl.withCaching_run_some _ hc] at h
        simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
        subst h
        exact hc
    rw [e, QueryImpl.withCaching_run_some _ (le.2 cached), map_pure]

/-- A computation with no uniform draw reads only cached values in its last world, and in each
larger world. -/
private theorem settled_of_mem_support {α : Type} (oa : OracleComp (unifSpec + StreamWorld hs C) α)
    (cachedOnly : AllQueriesSatisfy oa fun t => t.isRight = true) :
    ∀ (w : World hs C) (z : α × World hs C), z ∈ support ((simulateQ worldImpl oa).run w) →
      Settled z.2 oa z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w z h
    rw [simulateQ_pure, StateT.run_pure] at h
    simp only [support_pure, Set.mem_singleton_iff] at h
    subst h
    exact Settled.of_pure _ _
  | query_bind t k ih =>
    intro w z h
    obtain ⟨ht, hk⟩ := (allQueriesSatisfy_query_bind_iff t k _).1 cachedOnly
    have split : ∀ w₀ : World hs C, (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w₀ =
        (worldImpl t).run w₀ >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 := by
      intro w₀
      simp
    rw [split] at h
    simp only [support_bind, Set.mem_iUnion] at h
    obtain ⟨p, hp, hz⟩ := h
    have rest := ih p.1 (hk p.1) p.2 z hz
    unfold Settled at rest ⊢
    rw [split, worldImpl_cached_right ht hp z.2 (run_support_le _ p.2 z hz), pure_bind]
    exact rest

/-- A computation with no uniform draw that gives `a` from a world above `w₀` reads only cached
values in each world above its last world. -/
theorem ReachedFrom.settled {α : Type} {w₀ W : World hs C}
    {oa : OracleComp (unifSpec + StreamWorld hs C) α} {a : α} (h : ReachedFrom w₀ oa a W)
    (cachedOnly : AllQueriesSatisfy oa fun t => t.isRight = true) : Settled W oa a := by
  obtain ⟨W₀, W₁, _, le, hs⟩ := h
  exact Settled.mono (settled_of_mem_support oa cachedOnly W₀ (a, W₁) hs) le

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The steps of the operators from a world above `w₀`, one after the other. When the step of each
operator from a world above `w₀` gives a result with `Q`, the steps of all operators give results
with `Q` in the last world. -/
private theorem support_sequenceFin_above {α : Type} :
    ∀ {n : ℕ} (Q : Fin n → α → World hs C → Prop),
      (∀ i a w w', Q i a w → w ≤ w' → Q i a w') →
      ∀ (X : Fin n → StateT (World hs C) ProbComp α) (w₀ : World hs C),
        (∀ i w z, w₀ ≤ w → z ∈ support ((X i).run w) → w ≤ z.2 ∧ Q i z.1 z.2) →
        ∀ w z, w₀ ≤ w → z ∈ support ((OverPermutation.sequenceFin X).run w) →
          w ≤ z.2 ∧ ∀ i, Q i (z.1 i) z.2
  | 0, Q, _, X, _, _, w, z, _, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at h
      subst h
      exact ⟨le_rfl, fun i => i.elim0⟩
  | n + 1, Q, mono, X, w₀, hX, w, z, hw, h => by
      simp only [OverPermutation.sequenceFin, StateT.run_bind, StateT.run_pure, support_bind,
        Set.mem_iUnion, support_pure, Set.mem_singleton_iff] at h
      obtain ⟨p, hp, q, hq, hz⟩ := h
      subst hz
      have h0 := hX 0 w p hw hp
      have rest := support_sequenceFin_above (fun i => Q i.succ) (fun i => mono i.succ)
        (fun i => X i.succ) w₀ (fun i => hX i.succ) p.2 q (hw.trans h0.1) hq
      refine ⟨h0.1.trans rest.1, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa using mono 0 _ _ _ h0.2 rest.1
      | succ j => simpa using rest.2 j

section Round

variable {ρ₀ ρ α : Type} (D : Coalition C)
  (loc : ρ₀ → OracleComp (unifSpec + StreamWorld hs C) ρ) (out : ρ₀ → ρ → Mail C E)
  (post : ρ₀ → ρ → Mail C E → OracleComp (unifSpec + StreamWorld hs C) (Option α))

/-- The inbox of operator `j` in a round of entries with the local results `rs` and the messages
`sent` of the corrupt operators. -/
def entryInbox (st : C.Party → Option ρ₀) (rs : C.Party → Option ρ)
    (sent : C.Party → C.Party → Option (Msg E)) (j : C.Party) : Mail C E :=
  roundInbox D sent (fun k => roundStep ((cutRound loc out post st).2.1 k)
    ((cutRound loc out post st).2.2 k) (rs k)) j

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The inbox contains the message of each live honest sender that completes its local step. -/
theorem entryInbox_live {st : C.Party → Option ρ₀} {rs : C.Party → Option ρ}
    {sent : C.Party → C.Party → Option (Msg E)} {j k : C.Party} {e : ρ₀} {r : ρ}
    (hk : k ∉ D.1) (he : st k = some e) (hr : rs k = some r) :
    entryInbox D loc out post st rs sent j k = out e r j := by
  simp [entryInbox, roundInbox, hk, hr, roundStep, Step.delivered, cutRound, he]

/-- In an honest round, exactly the live entries produce local results. -/
private theorem entryLocals_facts (honest : ∀ i : C.Party, i ∉ D.1) (st : C.Party → Option ρ₀)
    (w : World hs C) (z : (C.Party → Option ρ) × World hs C)
    (h : z ∈ support ((OverPermutation.sequenceFin
      (roundLocal worldRoles D (cutRound loc out post st).1)).run w)) :
    w ≤ z.2 ∧ ∀ i, (st i = none → z.1 i = none) ∧
      ∀ e, st i = some e → ∃ r, z.1 i = some r ∧ ReachedFrom w (loc e) r z.2 := by
  refine support_sequenceFin_above
    (fun (i : C.Party) (o : Option ρ) (W : World hs C) => (st i = none → o = none) ∧
      ∀ e, st i = some e → ∃ r, o = some r ∧ ReachedFrom w (loc e) r W)
    (fun i o W W' hq hle => ⟨hq.1, fun e he => by
      obtain ⟨r, h1, h2⟩ := hq.2 e he
      exact ⟨r, h1, ReachedFrom.mono h2 le_rfl hle⟩⟩) _ w (fun i w' z' hw' hz' => ?_) w z le_rfl h
  unfold roundLocal cutRound at hz'
  rw [ite_eq_right (honest i)] at hz'
  cases hx : st i with
  | none =>
    simp only [hx, Option.map_none, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨le_rfl, fun _ => rfl, fun e h => nomatch h⟩
  | some x =>
    simp only [hx, Option.map_some, worldRoles, StateT.run_map, support_map] at hz'
    obtain ⟨p, hp, rfl⟩ := hz'
    refine ⟨run_support_le _ w' p hp, ⟨fun h => by simp at h, fun e he => ?_⟩⟩
    obtain rfl := Option.some.inj he
    exact ⟨p.1, rfl, w', p.2, hw', le_rfl, hp⟩

/-- Surviving states come from final local steps. For a live operator with a local result and an
inbox free of aborts, its outcome is reachable from its final step on that inbox. -/
private theorem entryRest_facts (honest : ∀ i : C.Party, i ∉ D.1)
    (net : NetAdversary (StreamWorld hs C) C E) (state : net.State) (st : C.Party → Option ρ₀)
    (rs : C.Party → Option ρ) (w : World hs C)
    (z : (net.State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support ((roundRest D net loc out post state st rs).run w)) :
    w ≤ z.2 ∧ ∃ sent : C.Party → C.Party → Option (Msg E), ∀ j,
      (z.1.2 j = none ∨ ∃ e r, st j = some e ∧ rs j = some r ∧
        ReachedFrom w (post e r (entryInbox D loc out post st rs sent j)) (z.1.2 j) z.2) ∧
      ∀ e r, st j = some e → rs j = some r →
        (C.parties.any fun k => Msg.isAbort (entryInbox D loc out post st rs sent j k)) = false →
        ReachedFrom w (post e r (entryInbox D loc out post st rs sent j)) (z.1.2 j) z.2 := by
  unfold roundRest at hz
  by_cases dead : ∀ i, i ∉ D.1 → rs i = none
  · rw [ite_eq_left dead] at hz
    simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨le_rfl, fun _ _ => none, fun j => ⟨Or.inl rfl, fun e r _ hr =>
      absurd (dead j (honest j)) (by simp [hr])⟩⟩
  rw [ite_eq_right dead, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  have hy' : w ≤ y.2 := run_support_le _ w y hy
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨os, hos, hz⟩ := hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  have fin := support_sequenceFin_above
    (fun (j : C.Party) (o : Option α) (W : World hs C) => (o = none ∨ ∃ e r, st j = some e ∧
        rs j = some r ∧ ReachedFrom w (post e r (entryInbox D loc out post st rs y.1.2 j)) o W) ∧
      ∀ e r, st j = some e → rs j = some r →
        (C.parties.any fun k => Msg.isAbort (entryInbox D loc out post st rs y.1.2 j k)) =
          false →
        ReachedFrom w (post e r (entryInbox D loc out post st rs y.1.2 j)) o W)
    (fun j o W W' hq hle => ⟨hq.1.imp_right fun ⟨e, r, he, hr, h⟩ =>
      ⟨e, r, he, hr, ReachedFrom.mono h le_rfl hle⟩,
      fun e r he hr ab => ReachedFrom.mono (hq.2 e r he hr ab) le_rfl hle⟩)
    _ w (fun j w' z' hw' hz' => ?_) y.2 os hy' hos
  · exact ⟨hy'.trans fin.1, y.1.2, fin.2⟩
  unfold roundFinish at hz'
  cases hr : rs j with
  | none =>
    simp only [hr, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    subst hz'
    exact ⟨le_rfl, Or.inl rfl, fun e r _ h => nomatch h⟩
  | some r =>
    simp only [hr, ite_eq_right (honest j)] at hz'
    split_ifs at hz' with ab
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      subst hz'
      refine ⟨le_rfl, ⟨Or.inl rfl, fun e r' _ _ h => ?_⟩⟩
      exact (Bool.false_ne_true (h.symm.trans (by simpa [entryInbox] using ab))).elim
    cases hx : st j with
    | none =>
      simp only [cutRound, hx, worldRoles, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz'
      subst hz'
      exact ⟨le_rfl, ⟨Or.inl rfl, fun e r' h => by simp at h⟩⟩
    | some x =>
      simp only [cutRound, hx, worldRoles] at hz'
      refine ⟨run_support_le _ w' z' hz', ⟨Or.inr ⟨x, r, rfl, rfl, w', z'.2, hw', le_rfl, hz'⟩,
        fun e r' he hr' _ => ?_⟩⟩
      obtain rfl := Option.some.inj he
      obtain rfl := Option.some.inj hr'
      exact ⟨w', z'.2, hw', le_rfl, hz'⟩

/-- The facts of a phase of one round with no corrupt operator, for a program of one round at each
entry. -/
theorem cutPhase_oneRound_facts (honest : ∀ i : C.Party, i ∉ D.1)
    (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (hx : ∀ e, prog e = oneRound (loc e) (out e) (post e))
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C)
    (z : (net.State × (C.Party → Option α)) × World hs C)
    (hz : z ∈ support (cutPhase D net (fuel + 1) prog c)) :
    c.2 ≤ z.2 ∧ ∃ (rs : C.Party → Option ρ) (sent : C.Party → C.Party → Option (Msg E)),
      (∀ i, c.1.2 i = none → rs i = none) ∧
      (∀ i e, c.1.2 i = some e → ∃ r, rs i = some r ∧ ReachedFrom c.2 (loc e) r z.2) ∧
      ∀ j, (z.1.2 j = none ∨ ∃ e r, c.1.2 j = some e ∧ rs j = some r ∧
          ReachedFrom c.2 (post e r (entryInbox D loc out post c.1.2 rs sent j)) (z.1.2 j) z.2) ∧
        ∀ e r, c.1.2 j = some e → rs j = some r →
          (C.parties.any fun k => Msg.isAbort (entryInbox D loc out post c.1.2 rs sent j k)) =
            false →
          ReachedFrom c.2 (post e r (entryInbox D loc out post c.1.2 rs sent j)) (z.1.2 j) z.2 := by
  rw [cutPhase_oneRound D net fuel prog loc out post hx c, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨p, hp, hz⟩ := hz
  obtain ⟨le₁, locals⟩ := entryLocals_facts D loc out post honest c.1.2 c.2 p hp
  obtain ⟨le₂, sent, rest⟩ := entryRest_facts D loc out post honest net c.1.1 c.1.2 p.1 p.2 z hz
  refine ⟨le₁.trans le₂, p.1, sent, fun i hi => (locals i).1 hi, fun i e he => ?_, fun j =>
    ⟨(rest j).1.imp_right fun ⟨e, r, he, hr, h⟩ => ⟨e, r, he, hr, ReachedFrom.mono h le₁ le_rfl⟩,
      fun e r he hr ab => ReachedFrom.mono ((rest j).2 e r he hr ab) le₁ le_rfl⟩⟩
  obtain ⟨r, h1, h2⟩ := (locals i).2 e he
  exact ⟨r, h1, ReachedFrom.mono h2 le_rfl le₂⟩

/-- A phase of one round moves the world along `Le` when the adversary, the local steps and the
last steps of the live entries each move it along `Le`. -/
theorem cutPhase_oneRound_world (Le : World hs C → World hs C → Prop) (refl : ∀ w, Le w w)
    (trans : ∀ a b c, Le a b → Le b c → Le a c)
    (net : NetAdversary (StreamWorld hs C) C E) (fuel : ℕ)
    (prog : ρ₀ → PartyM (StreamWorld hs C) C E RealSpec α)
    (c : (net.State × (C.Party → Option ρ₀)) × World hs C)
    (z : (net.State × (C.Party → Option α)) × World hs C)
    (hx : ∀ e, prog e = oneRound (loc e) (out e) (post e))
    (adv : ∀ state sent w y, y ∈ support ((simulateQ worldImpl (net.round state sent)).run w) →
      Le w y.2)
    (hloc : ∀ i e, c.1.2 i = some e → ∀ w p, p ∈ support ((simulateQ worldImpl (loc e)).run w) →
      Le w p.2)
    (hpost : ∀ i e, c.1.2 i = some e → ∀ r inbox w p,
      p ∈ support ((simulateQ worldImpl (post e r inbox)).run w) → Le w p.2)
    (hz : z ∈ support (cutPhase D net (fuel + 1) prog c)) : Le c.2 z.2 := by
  rw [cutPhase_oneRound D net fuel prog loc out post hx c, StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨p, hp, hz⟩ := hz
  have l₁ := (support_sequenceFin Le refl trans (fun _ _ _ => True) (fun _ _ _ _ _ _ => trivial) _
    (fun i w z' hz' => ?_) c.2 p hp).1
  rotate_left
  · refine ⟨?_, trivial⟩
    unfold roundLocal cutRound at hz'
    split_ifs at hz'
    · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      rw [hz']; exact refl w
    cases hc : c.1.2 i with
    | none =>
      simp only [hc, Option.map_none, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
      rw [hz']
      exact refl w
    | some e =>
      simp only [hc, Option.map_some, worldRoles, StateT.run_map, support_map] at hz'
      obtain ⟨q, hq, rfl⟩ := hz'
      exact hloc i e hc w q hq
  refine trans _ _ _ l₁ ?_
  unfold roundRest at hz
  split_ifs at hz
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact refl _
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨y, hy, hz⟩ := hz
  rw [StateT.run_bind] at hz
  simp only [support_bind, Set.mem_iUnion] at hz
  obtain ⟨os, hos, hz⟩ := hz
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  refine trans _ _ _ (adv _ _ p.2 y hy) ((support_sequenceFin Le refl trans (fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) _ (fun j w z' hz' => ⟨?_, trivial⟩) y.2 os hos).1)
  unfold roundFinish at hz'
  split at hz'
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    rw [hz']; exact refl w
  split_ifs at hz'
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    rw [hz']; exact refl w
  · simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz'
    rw [hz']; exact refl w
  cases hc : c.1.2 j with
  | none =>
    simp only [cutRound, hc, worldRoles, simulateQ_pure, StateT.run_pure, support_pure,
      Set.mem_singleton_iff] at hz'
    rw [hz']
    exact refl w
  | some e =>
    simp only [cutRound, hc, worldRoles] at hz'
    exact hpost j e hc _ _ w z' hz'

end Round

end ThresholdLeanXmss.Mpc

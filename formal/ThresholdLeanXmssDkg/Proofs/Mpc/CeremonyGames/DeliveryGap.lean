module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.DeliveryEmulation
public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.CorrectDealer

/-!
# Acceptance gap between real and delivered games

The two runs agree until the fault flag. Its probability bounds the change in acceptance when the
game delivers the dealer tree.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

variable {C : Committee} {E : Type}

/-! ## A simulation and the proof world as one handler -/

section Stack

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]

/-- A handler with its own state, run in the proof world, as one handler on the pair of states. -/
private def stackImpl {κ : Type} {spec : OracleSpec κ} {S : Type}
    (impl : QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld hs C)))) :
    QueryImpl spec (StateT (S × World hs C) ProbComp) := fun t =>
  StateT.mk fun sw => (fun z => (z.1.1, (z.1.2, z.2))) <$>
    (simulateQ worldImpl ((impl t).run sw.1)).run sw.2

/-- A run in the proof world of a run of a handler is the run of the joined handler. -/
private theorem run_stack {κ : Type} {spec : OracleSpec κ} {S : Type}
    (impl : QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld hs C)))) {α : Type}
    (oa : OracleComp spec α) (s : S) (w : World hs C) :
    (simulateQ worldImpl ((simulateQ impl oa).run s)).run w =
      (fun z => ((z.1, z.2.1), z.2.2)) <$> (simulateQ (stackImpl impl) oa).run (s, w) := by
  induction oa using OracleComp.inductionOn generalizing s w with
  | pure a => simp
  | query_bind t k ih =>
    have split : (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
        (impl t).run s >>= fun p => (simulateQ impl (k p.1)).run p.2 := by simp
    rw [split, simulateQ_bind, StateT.run_bind]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, stackImpl, StateT.run_mk,
      bind_map_left, map_bind, ih]

end Stack

/-! ## The delivered step is the real step and one read -/

section Step

variable {ι₀ : Type} {hs₀ : OracleSpec ι₀}

/-- A delivered ceremony is the ceremony and then the delivery of the dealer tree. -/
private theorem deliveredRequest_run (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {α : Type} (A : NetAdversary hs₀ C E) (tree : F.Request) (s : SessionState F A.State α) :
    (deliveredRequest publicRoles hash mode D sessions prog monitor A tree).run s =
      (sessionRequest publicRoles hash mode D sessions prog monitor A tree).run s >>=
        fun p => if s.held.kept.length < sessions then
          F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree >>=
            fun reference => pure (deliverOutput D reference p.1,
              { p.2 with held := ⟨p.2.held.keys, (tree, deliverOutput D reference p.1) :: p.2.held.kept.tail⟩ })
        else pure p := by
  unfold deliveredRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with hlt
  · simp [StateT.run_bind, StateT.run_lift, publicRoles, StateT.run_modify]
  · simp

end Step

/-! ## The reads of the monitor -/

section Reads

/-- After a ceremony with `wrongOutput`, the dealer tree is settled in the world, and with no flag
the delivery keeps each output. -/
private theorem sessionRequest_reads (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hash.toHash.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hash.toHash.prf seed x) (IsWorldHash HashSpec C))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    {α : Type} (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : F.Request)
    (s : SessionState F A.State α) (w : World HashSpec C)
    (hc : s.held.kept.length < sessions)
    {q : ((C.Party → Option F.Out) × SessionState F A.State α) × World HashSpec C}
    (hq : q ∈ support ((simulateQ worldImpl ((sessionRequest publicRoles hash mode D
      sessions prog (wrongOutput hash.toHash D) A tree).run s)).run w)) :
    ∃ reference, Settled q.2
        (F.evaluate hash.toHash (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree) reference ∧
      (q.1.2.flag = false → deliverOutput D reference q.1.1 = q.1.1) ∧
      q.1.2.held = ⟨s.held.keys, (tree, q.1.1) :: s.held.kept⟩ := by
  unfold sessionRequest at hq
  simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, ↓reduceIte, StateT.run_lift, publicRoles,
    simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion, simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff, exists_prop, StateT.run_set] at hq
  obtain ⟨_, ⟨p₁, -, rfl⟩, _, ⟨p₂, -, rfl⟩, _, ⟨p₃, hp₃, rfl⟩, _, ⟨p₄, hp₄, rfl⟩, rfl⟩ := hq
  simp only [wrongOutput, simulateQ_bind, StateT.run_bind, support_bind, Set.mem_iUnion,
    simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff, exists_prop] at hp₃
  obtain ⟨⟨reference, wm⟩, hr, rfl⟩ := hp₃
  have settled := (replays_of_allQueries (MpcFamily.evaluate_allQueries F _ hash.toHash lanesQ prfQ
    (gameParam D s.held.keys) (gameSeeds D s.held.keys) tree) p₂.2 _ hr).2
  have hle : wm ≤ p₄.2 := run_support_le _ _ p₄ hp₄
  refine ⟨reference, settled.mono hle, fun hflag => ?_, rfl⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and] at hflag
  obtain ⟨⟨-, hwrong⟩, -⟩ := hflag
  funext i
  unfold deliverOutput committed
  by_cases hi : i ∈ D.1
  · simp [hi]
  · cases hok : p₄.1.2 with
    | false => simp [hi]
    | true =>
      cases ho : p₂.1.2 i with
      | none => simp [hi, ho]
      | some t =>
        have := hwrong i hi (by simp [ho])
        simp only [hi, ↓reduceIte, ho, Option.map_some]
        by_contra hne
        exact this (by rw [ho]; exact fun h => hne h.symm)

end Reads

/-! ## Agreement until the flag -/

section Agree

/-- A continuation that keeps each result off `bad` and stays in `bad` keeps the law off `bad`. -/
private theorem prEvent_bind_keep {β : Type} (x : ProbComp β) (g : β → ProbComp β) (P bad : β → Prop)
    (h : ∀ q ∈ support x, (¬ bad q → g q = pure q) ∧ (bad q → ∀ q' ∈ support (g q), bad q')) :
    Pr{let q ← x >>= g}[P q ∧ ¬ bad q] = Pr{let q ← x}[P q ∧ ¬ bad q] := by
  conv_rhs => rw [← bind_pure x]
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun q => ?_
  by_cases hq : q ∈ support x
  · by_cases hb : bad q
    · have left : Pr{let q' ← g q}[P q' ∧ ¬ bad q'] = 0 :=
        prEvent_eq_zero_of_forall_mem_support _ _ fun q' hq' hP => hP.2 ((h q hq).2 hb q' hq')
      have right : Pr{let q' ← (pure q : ProbComp β)}[P q' ∧ ¬ bad q'] = 0 :=
        prEvent_eq_zero_of_forall_mem_support _ _ fun q' hq' hP => by
          rw [support_pure, Set.mem_singleton_iff] at hq'
          exact hP.2 (hq' ▸ hb)
      rw [left, right]
    · rw [(h q hq).1 hb]
  · rw [prEvent_eq_zero_of_not_mem_support _ hq, zero_mul, zero_mul]

/-- One step of the joined handler. -/
private theorem stackImpl_run {κ : Type} {spec : OracleSpec κ} {S : Type}
    (impl : QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld HashSpec C))))
    (t : spec.Domain) (sw : S × World HashSpec C) :
    (stackImpl impl t).run sw =
      (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ worldImpl ((impl t).run sw.1)).run sw.2 := rfl

/-- With `wrongOutput` in both, the real step and the delivered step agree until the flag. -/
private theorem agreeUntilBad_delivered (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hash.toHash.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hash.toHash.prf seed x) (IsWorldHash HashSpec C))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X) :
    QueryImpl.AgreeUntilBad
      (stackImpl (mpcImpl publicRoles hash mode D sessions prog
        (wrongOutput hash.toHash D) A))
      (stackImpl (deliveredImpl publicRoles hash mode D sessions prog
        (wrongOutput hash.toHash D) A))
      (fun sw => sw.1.flag = true) := by
  intro t sw hsw Q
  rcases t with ((n | x) | ((tree | x) | (_ | state)))
  · rfl
  · rfl
  · rw [stackImpl_run, stackImpl_run]
    change Pr{let z ← (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ worldImpl
        ((sessionRequest publicRoles hash mode D sessions prog
          (wrongOutput hash.toHash D) A.net tree).run sw.1)).run sw.2}[Q z ∧ ¬ z.2.1.flag = true] =
      Pr{let z ← (fun z => (z.1.1, (z.1.2, z.2))) <$> (simulateQ worldImpl
        ((deliveredRequest publicRoles hash mode D sessions prog
          (wrongOutput hash.toHash D) A.net tree).run sw.1)).run sw.2}[Q z ∧ ¬ z.2.1.flag = true]
    rw [deliveredRequest_run, simulateQ_bind, StateT.run_bind, prEvent_map, prEvent_map]
    refine (prEvent_bind_keep _ _
      (fun q : ((C.Party → Option F.Out) × SessionState F A.net.State X.State) ×
        World HashSpec C => Q (q.1.1, (q.1.2, q.2)))
      (fun q : ((C.Party → Option F.Out) × SessionState F A.net.State X.State) ×
        World HashSpec C => q.1.2.flag = true) fun q hq => ?_).symm
    by_cases hc : sw.1.held.kept.length < sessions
    · obtain ⟨reference, settled, hdeliver, hheld⟩ := sessionRequest_reads hash lanesQ prfQ F
        mode D sessions prog A.net tree sw.1 sw.2 hc hq
      unfold Settled at settled
      simp only [hc, ↓reduceIte, simulateQ_bind, StateT.run_bind, settled, pure_bind, simulateQ_pure,
        StateT.run_pure]
      refine ⟨fun hb => ?_, fun hb q' hq' => ?_⟩
      · have hkeep : q.1.2.held = ⟨q.1.2.held.keys, (tree, q.1.1) :: q.1.2.held.kept.tail⟩ := by
          rw [hheld]
          rfl
        rw [hdeliver (by simpa using hb), ← hkeep]
      · rw [support_pure, Set.mem_singleton_iff] at hq'
        rw [hq']
        exact hb
    · simp only [hc, ↓reduceIte, simulateQ_pure, StateT.run_pure]
      exact ⟨fun _ => trivial, fun hb q' hq' => by
        rw [support_pure, Set.mem_singleton_iff] at hq'
        rw [hq']
        exact hb⟩
  · rfl
  · rfl
  · rfl

end Agree

/-! ## The flag stays set -/

section Flag

variable {ι₀ : Type} {hs₀ : OracleSpec ι₀}

/-- A ceremony keeps a set flag. -/
private theorem sessionRequest_flag (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {α : Type} (A : NetAdversary hs₀ C E) (tree : F.Request) (s : SessionState F A.State α)
    (hs : s.flag = true) {z : (C.Party → Option F.Out) × SessionState F A.State α}
    (hz : z ∈ support ((sessionRequest publicRoles hash mode D sessions prog monitor A
      tree).run s)) : z.2.flag = true := by
  unfold sessionRequest at hz
  by_cases hc : s.held.kept.length < sessions
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, ↓reduceIte, StateT.run_lift, publicRoles,
      StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff, exists_prop, bind_assoc] at hz
    obtain ⟨_, -, _, -, _, -, _, -, rfl⟩ := hz
    simp [hs]
  · simp only [StateT.run_bind, StateT.run_get, pure_bind, hc, ↓reduceIte, StateT.run_pure,
      support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs

/-- A delivered ceremony keeps a set flag. -/
private theorem deliveredRequest_flag (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {α : Type} (A : NetAdversary hs₀ C E) (tree : F.Request) (s : SessionState F A.State α)
    (hs : s.flag = true) {z : (C.Party → Option F.Out) × SessionState F A.State α}
    (hz : z ∈ support ((deliveredRequest publicRoles hash mode D sessions prog monitor A
      tree).run s)) : z.2.flag = true := by
  rw [deliveredRequest_run, mem_support_bind_iff] at hz
  obtain ⟨p, hp, hz⟩ := hz
  have hp' := sessionRequest_flag hash F mode D sessions prog monitor A tree s hs hp
  split_ifs at hz
  · rw [mem_support_bind_iff] at hz
    obtain ⟨_, -, hz⟩ := hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hp'
  · rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hp'

/-- Each step of `mpcImpl` keeps a set flag. -/
private theorem mpcImpl_flag (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {X : MpcAux hs₀ F} (A : MpcAdversary hs₀ F E X)
    (t : ((unifSpec + hs₀) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) (hs : s.flag = true)
    (z) (hz : z ∈ support ((mpcImpl publicRoles hash mode D sessions prog monitor
      A t).run s)) : z.2.flag = true := by
  rcases t with (t | ((tree | x) | (_ | state)))
  · simp only [mpcImpl, StateT.run_lift, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff, exists_prop] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · exact sessionRequest_flag hash F mode D sessions prog monitor A.net tree s hs hz
  · simp only [mpcImpl, mpcAuxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      publicRoles, StateT.run_set, StateT.run_pure, support_bind, Set.mem_iUnion, support_pure,
      Set.mem_singleton_iff, exists_prop, bind_assoc] at hz
    obtain ⟨_, -, rfl⟩ := hz
    exact hs
  · simp only [mpcImpl] at hz
    rw [hz]
    exact hs
  · simp only [mpcImpl] at hz
    rw [hz]
    exact hs

/-- Each step of `deliveredImpl` keeps a set flag. -/
private theorem deliveredImpl_flag (hash : Hash C (OracleComp (unifSpec + hs₀))) (F : MpcFamily C)
    (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + hs₀) (C.Party → PartyM hs₀ C E RealSpec F.Out))
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs₀) Bool)
    {X : MpcAux hs₀ F} (A : MpcAdversary hs₀ F E X)
    (t : ((unifSpec + hs₀) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) (hs : s.flag = true)
    (z) (hz : z ∈ support ((deliveredImpl publicRoles hash mode D sessions prog monitor
      A t).run s)) : z.2.flag = true := by
  rcases t with (t | ((tree | x) | (_ | state)))
  · exact mpcImpl_flag hash F mode D sessions prog monitor A _ s hs z hz
  · exact deliveredRequest_flag hash F mode D sessions prog monitor A.net tree s hs hz
  · exact mpcImpl_flag hash F mode D sessions prog monitor A _ s hs z hz
  · exact mpcImpl_flag hash F mode D sessions prog monitor A _ s hs z hz
  · exact mpcImpl_flag hash F mode D sessions prog monitor A _ s hs z hz

end Flag

/-- A flag that each step keeps also stays in the stack with the world. -/
private theorem stackImpl_preserves {κ : Type} {spec : OracleSpec κ} {S : Type}
    (impl : QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld HashSpec C))))
    (bad : S → Prop) (h : ∀ t s, bad s → ∀ z ∈ support ((impl t).run s), bad z.2) :
    QueryImpl.PreservesInv (stackImpl impl) (fun sw => bad sw.1) := by
  intro t sw hsw z hz
  rw [stackImpl_run, support_map] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  exact h t sw.1 hsw z'.1 (mem_support_of_mem_support_simulateQ_run _ _ _ hz')

/-! ## The bound until the flag -/

section Bound

/-- Two runs that agree until `bad` differ on an event by at most the mass of `bad`. -/
private theorem prEvent_le_add_bad {κ σ α : Type} {spec : OracleSpec κ} {impl₁ impl₂ : QueryImpl spec (StateT σ ProbComp)}
    {bad : σ → Prop} (h : QueryImpl.AgreeUntilBad impl₁ impl₂ bad)
    (h₁ : QueryImpl.PreservesInv impl₁ bad) (h₂ : QueryImpl.PreservesInv impl₂ bad)
    (oa : OracleComp spec α) (s : σ) (P : α × σ → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s}[P z] ≤
        Pr{let z ← (simulateQ impl₂ oa).run s}[P z] + Pr{let z ← (simulateQ impl₁ oa).run s}[bad z.2] ∧
      Pr{let z ← (simulateQ impl₂ oa).run s}[P z] ≤
        Pr{let z ← (simulateQ impl₁ oa).run s}[P z] + Pr{let z ← (simulateQ impl₁ oa).run s}[bad z.2] := by
  have split : ∀ (impl : QueryImpl spec (StateT σ ProbComp)),
      Pr{let z ← (simulateQ impl oa).run s}[P z] ≤
        Pr{let z ← (simulateQ impl oa).run s}[P z ∧ ¬ bad z.2] +
          Pr{let z ← (simulateQ impl oa).run s}[bad z.2] := fun impl =>
    (prEvent_mono _ _ _ fun z hz => (em (bad z.2)).symm.imp (fun hb => ⟨hz, hb⟩) id).trans
      (prEvent_or_le _ _ _)
  have same := h.prEvent_simulateQ_run_and_not_bad_eq h₁ h₂ oa s P
  have badSame := h.prEvent_simulateQ_run_bad_eq h₁ h₂ oa s
  have drop : ∀ (impl : QueryImpl spec (StateT σ ProbComp)),
      Pr{let z ← (simulateQ impl oa).run s}[P z ∧ ¬ bad z.2] ≤
        Pr{let z ← (simulateQ impl oa).run s}[P z] := fun impl =>
    prEvent_mono _ _ _ fun _ hz => hz.1
  refine ⟨(split impl₁).trans (add_le_add_left (same.trans_le (drop impl₂)) _), ?_⟩
  refine (split impl₂).trans ?_
  rw [← badSame]
  exact add_le_add_left (same.symm.trans_le (drop impl₁)) _

/-- Two values that each lie within `c` of the other differ by at most `c` as reals. -/
private theorem abs_toReal_sub_le {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hab : a ≤ b + c)
    (hba : b ≤ a + c) : |a.toReal - b.toReal| ≤ c.toReal := by
  have h₁ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hc⟩) hab
  have h₂ := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hc⟩) hba
  rw [ENNReal.toReal_add hb hc] at h₁
  rw [ENNReal.toReal_add ha hc] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- The event of a projection of a run in the world is the event of the run of the stack. -/
private theorem prEvent_law_run {κ S β : Type} {spec : OracleSpec κ}
    (impl : QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld HashSpec C))))
    (main : OracleComp spec Bool) (f : Bool × S → β) (E : β → Prop) (s : S) (w : World HashSpec C) :
    Pr{let b ← law (f <$> (simulateQ impl main).run s) w}[E b] =
      Pr{let z ← (simulateQ (stackImpl impl) main).run (s, w)}[E (f (z.1, z.2.1))] := by
  simp only [law, StateT.run'_eq, simulateQ_map, StateT.run_map, run_stack, Functor.map_map]

/-- After a common initial phase, games that agree until the flag differ in acceptance by at most
the probability of the flag. -/
private theorem gap_of_agree {γ S κ : Type} {spec : OracleSpec κ}
    (seed : OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (implR implD : γ → QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld HashSpec C))))
    (st : γ → S) (main : OracleComp spec Bool) (flag : S → Bool)
    (agree : ∀ r, QueryImpl.AgreeUntilBad (stackImpl (implR r)) (stackImpl (implD r))
      fun sw => flag sw.1 = true)
    (presR : ∀ r, QueryImpl.PreservesInv (stackImpl (implR r)) fun sw => flag sw.1 = true)
    (presD : ∀ r, QueryImpl.PreservesInv (stackImpl (implD r)) fun sw => flag sw.1 = true)
    (w : World HashSpec C) :
    |(Pr{let b ← law (seed >>= fun r => (·.1) <$> (simulateQ (implR r) main).run (st r)) w}[b = true]).toReal -
        (Pr{let b ← law (seed >>= fun r => (·.1) <$> (simulateQ (implD r) main).run (st r)) w}[b = true]).toReal| ≤
      (Pr{let b ← law (seed >>= fun r => (fun z => flag z.2) <$> (simulateQ (implR r) main).run
        (st r)) w}[b = true]).toReal := by
  have step : ∀ x : γ × World HashSpec C,
      Pr{let b ← law ((·.1) <$> (simulateQ (implR x.1) main).run (st x.1)) x.2}[b = true] ≤
          Pr{let b ← law ((·.1) <$> (simulateQ (implD x.1) main).run (st x.1)) x.2}[b = true] +
            Pr{let b ← law ((fun z => flag z.2) <$> (simulateQ (implR x.1) main).run (st x.1)) x.2}[b = true] ∧
        Pr{let b ← law ((·.1) <$> (simulateQ (implD x.1) main).run (st x.1)) x.2}[b = true] ≤
          Pr{let b ← law ((·.1) <$> (simulateQ (implR x.1) main).run (st x.1)) x.2}[b = true] +
            Pr{let b ← law ((fun z => flag z.2) <$> (simulateQ (implR x.1) main).run (st x.1)) x.2}[b = true] := by
    intro x
    rw [prEvent_law_run, prEvent_law_run, prEvent_law_run]
    exact prEvent_le_add_bad (agree x.1) (presR x.1) (presD x.1) main (st x.1, x.2)
      fun z => z.1 = true
  rw [law_bind', law_bind', law_bind', prEvent_bind_eq_tsum, prEvent_bind_eq_tsum,
    prEvent_bind_eq_tsum]
  have sum : ∀ (a b c : γ × World HashSpec C → ℝ≥0∞), (∀ x, a x ≤ b x + c x) →
      ∑' x, Pr{let z ← (simulateQ worldImpl seed).run w}[z = x] * a x ≤
        ∑' x, Pr{let z ← (simulateQ worldImpl seed).run w}[z = x] * b x +
          ∑' x, Pr{let z ← (simulateQ worldImpl seed).run w}[z = x] * c x := by
    intro a b c h
    rw [← _root_.tsum_add]
    refine _root_.tsum_le_tsum fun x => ?_
    rw [← mul_add]
    gcongr
    exact h x
  refine abs_toReal_sub_le ?_ ?_ ?_ (sum _ _ _ fun x => (step x).1) (sum _ _ _ fun x => (step x).2)
  all_goals
    rw [← prEvent_bind_eq_tsum]
    exact prEvent_ne_top _

end Bound

/-! ## The gap of the delivery -/

section Gap

variable [Field E] [Algebra Bit E]

/-- The delivered game returns the guess, the final state and the flag set by the monitor. -/
private def deliveredGameRun {ι : Type} {hs : OracleSpec ι} (hash : Hash C (OracleComp (unifSpec + hs)))
    (K : Constants C E) (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C)
    (sessions : ℕ) {X : MpcAux hs F} (A : MpcAdversary hs F E X)
    (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + hs) Bool) :
    OracleComp (unifSpec + hs) (Bool × SessionState F A.net.State X.State) := do
  let (state, keys, ok) ← seedPhase hash D A.net
  (simulateQ (deliveredImpl publicRoles hash mode D sessions
    (localSessionParties fun session i => sessionParty F hash K mode session i
      (committed ok keys i))
    monitor A) A.main).run (seedGenState (F := F) D state keys ok X.init)

/-- With `wrongOutput` in both games, the guess of the real game and the guess of the delivered game
differ by at most the mass of the flag, which is the acceptance of `mpcFaultGame`. -/
private theorem guessGap_wrongOutput (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E)
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X) :
    |streamAccepts (baseCache Th) ((·.1) <$> mpcGameRun F (hiddenHash (romHash C aes) D) K mode D sessions A (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D)) -
      streamAccepts (baseCache Th) ((·.1) <$> deliveredGameRun (hiddenHash (romHash C aes) D) K
        F mode D sessions A (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D))| ≤
      streamAccepts (baseCache Th) (mpcFaultGame F (hiddenHash (romHash C aes) D) K mode
        D sessions A) := by
  have key := gap_of_agree (seedPhase (hiddenHash (romHash C aes) D) D A.net)
    (fun r => mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
      (localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode
        session i (committed r.2.2 r.2.1 i))
      (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D) A)
    (fun r => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) mode D sessions
      (localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode
        session i (committed r.2.2 r.2.1 i))
      (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D) A)
    (fun r => seedGenState D r.1 r.2.1 r.2.2 X.init) A.main (·.flag)
    (fun _ => agreeUntilBad_delivered (hiddenHash (romHash C aes) D) (liftedHash_lanesQ aes)
      (liftedHash_prfQ aes) F mode D sessions _ A)
    (fun _ => stackImpl_preserves _ (fun s => s.flag = true) fun t s hs z hz =>
      mpcImpl_flag _ F mode D sessions _ _ A t s hs z hz)
    (fun _ => stackImpl_preserves _ (fun s => s.flag = true) fun t s hs z hz =>
      deliveredImpl_flag _ F mode D sessions _ _ A t s hs z hz)
    (baseCache Th, ∅)
  unfold mpcFaultGame mpcGameRun deliveredGameRun
  rw [streamAccepts_eq_world, streamAccepts_eq_world, streamAccepts_eq_world, map_bind, map_bind,
    map_bind]
  exact key

end Gap

/-! ## The monitor reaches only the flag -/

section Erase

variable {good : World HashSpec C → Prop}

/-- One law in each context is symmetric. -/
private theorem LawEq.symm {α : Type} {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    (h : LawEq good oa ob) : LawEq good ob oa :=
  fun β k w q hw => (h β k w q hw).symm

/-- Runs of a family of handlers have one law in each context, read through an idempotent map `e`
of the state, when each step has one law through `e` from two states with one image. -/
private theorem LawEq.simulateQ_run_erase (up : ∀ w w', good w → w ≤ w' → good w') {κ S I : Type}
    {spec : OracleSpec κ}
    (impl : I → QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld HashSpec C))))
    (e : S → S) (idem : ∀ s, e (e s) = e s)
    (h : ∀ i j t s s', e s = e s' →
      LawEq good ((fun p => (p.1, e p.2)) <$> (impl i t).run s)
        ((fun p => (p.1, e p.2)) <$> (impl j t).run s'))
    {α : Type} (oa : OracleComp spec α) :
    ∀ i j s s', e s = e s' →
      LawEq good ((fun p => (p.1, e p.2)) <$> (simulateQ (impl i) oa).run s)
        ((fun p => (p.1, e p.2)) <$> (simulateQ (impl j) oa).run s') := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    intro i j s s' hs
    simp only [simulateQ_pure, StateT.run_pure, map_pure, hs]
    exact LawEq.refl _ _
  | query_bind t k ih =>
    intro i j s s' hs
    have split : ∀ i s, (fun p => (p.1, e p.2)) <$>
        (simulateQ (impl i) (liftM (OracleSpec.query t) >>= k)).run s =
          (impl i t).run s >>= fun p =>
            (fun p => (p.1, e p.2)) <$> (simulateQ (impl i) (k p.1)).run p.2 :=
      fun _ _ => by simp [map_bind]
    rw [split, split]
    have first : LawEq good
        ((impl i t).run s >>= fun p => (fun p => (p.1, e p.2)) <$> (simulateQ (impl i) (k p.1)).run p.2)
        ((fun p => (p.1, e p.2)) <$> (impl i t).run s >>= fun q =>
          (fun p => (p.1, e p.2)) <$> (simulateQ (impl j) (k q.1)).run q.2) := by
      rw [bind_map_left]
      exact LawEq.bind up (LawEq.refl _ _) fun p => ih p.1 i j p.2 (e p.2) (idem p.2).symm
    have last : LawEq good
        ((fun p => (p.1, e p.2)) <$> (impl j t).run s' >>= fun q =>
          (fun p => (p.1, e p.2)) <$> (simulateQ (impl j) (k q.1)).run q.2)
        ((impl j t).run s' >>= fun p => (fun p => (p.1, e p.2)) <$> (simulateQ (impl j) (k p.1)).run p.2) := by
      rw [bind_map_left]
      exact LawEq.bind up (LawEq.refl _ _) fun p => ih p.1 j j (e p.2) p.2 (idem p.2)
    exact first.trans ((LawEq.bind_left (h i j t s s' hs) _).trans last)

/-- A continuation whose image depends only on the image of its input keeps one law. -/
private theorem LawEq.map_bind_of {α γ δ : Type} {oa ob : OracleComp (unifSpec + StreamWorld HashSpec C) α}
    (f : α → α) (f' : γ → δ) (K K' : α → OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (hK : ∀ p, f' <$> K p = f' <$> K (f p)) (hK' : ∀ p, f' <$> K' p = f' <$> K (f p))
    (h : LawEq good (f <$> oa) (f <$> ob)) :
    LawEq good (f' <$> (oa >>= K)) (f' <$> (ob >>= K')) := by
  have e : f' <$> (oa >>= K) = (f <$> oa) >>= fun q => f' <$> K q := by
    rw [map_bind, bind_map_left]
    exact congrArg _ (funext hK)
  have e' : f' <$> (ob >>= K') = (f <$> ob) >>= fun q => f' <$> K q := by
    rw [map_bind, bind_map_left]
    exact congrArg _ (funext hK')
  rw [e, e']
  exact LawEq.bind_left h _

variable {F : MpcFamily C} in
/-- **The state without the flag.** -/
private def eraseFlag {σ α : Type} (st : SessionState F σ α) : SessionState F σ α :=
  ⟨st.adversary, st.held, false, st.aux⟩

/-- A ceremony has one law without the flag for each two monitors and each two flags. -/
private theorem sessionRequest_erase (up : ∀ w w', good w → w ≤ w' → good w')
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {α : Type} (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : F.Request) (a : A.State) (h : SessionHeld F)
    (fl fl' : Bool) (x : α) :
    LawEq good
      ((fun p : (C.Party → Option F.Out) × SessionState F A.State α => (p.1, eraseFlag p.2)) <$>
        (sessionRequest publicRoles hash mode D sessions prog monitor A tree).run
          ⟨a, h, fl, x⟩)
      ((fun p : (C.Party → Option F.Out) × SessionState F A.State α => (p.1, eraseFlag p.2)) <$>
        (sessionRequest publicRoles hash mode D sessions prog monitor' A tree).run
          ⟨a, h, fl', x⟩) := by
  unfold sessionRequest
  simp only [StateT.run_bind, StateT.run_get, pure_bind, publicRoles, eraseFlag]
  split_ifs
  · simp only [StateT.run_bind, StateT.run_lift, StateT.run_set, StateT.run_pure, map_bind, map_pure,
      bind_assoc, pure_bind]
    refine LawEq.bind up (LawEq.refl _ _) fun _ => LawEq.bind up (LawEq.refl _ _) fun _ => ?_
    exact (LawEq.drop _ _ _).trans (LawEq.symm (LawEq.drop _ _ _))
  · exact LawEq.refl _ _

/-- A delivered ceremony has one law without the flag for each two monitors and each two flags. -/
private theorem deliveredRequest_erase (up : ∀ w w', good w → w ≤ w' → good w')
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {α : Type} (A : NetAdversary (StreamWorld HashSpec C) C E) (tree : F.Request) (a : A.State) (h : SessionHeld F)
    (fl fl' : Bool) (x : α) :
    LawEq good
      ((fun p : (C.Party → Option F.Out) × SessionState F A.State α => (p.1, eraseFlag p.2)) <$>
        (deliveredRequest publicRoles hash mode D sessions prog monitor A tree).run
          ⟨a, h, fl, x⟩)
      ((fun p : (C.Party → Option F.Out) × SessionState F A.State α => (p.1, eraseFlag p.2)) <$>
        (deliveredRequest publicRoles hash mode D sessions prog monitor' A tree).run
          ⟨a, h, fl', x⟩) := by
  rw [deliveredRequest_run, deliveredRequest_run]
  refine LawEq.map_bind_of _ _ _ _ (fun p => ?_) (fun p => ?_)
    (sessionRequest_erase up hash F mode D sessions prog monitor monitor' A tree a h fl
      fl' x)
  all_goals
    dsimp only
    split_ifs <;> simp [eraseFlag]

/-- A step of `mpcImpl` has one law without the flag for each two monitors and each two states
that differ only in the flag. -/
private theorem mpcImpl_erase (up : ∀ w w', good w → w ≤ w' → good w')
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s s' : SessionState F A.net.State X.State) (hs : eraseFlag s = eraseFlag s') :
    LawEq good
      ((fun p => (p.1, eraseFlag p.2)) <$>
        (mpcImpl publicRoles hash mode D sessions prog monitor A t).run s)
      ((fun p => (p.1, eraseFlag p.2)) <$>
        (mpcImpl publicRoles hash mode D sessions prog monitor' A t).run s') := by
  obtain ⟨a, h, fl, x⟩ := s
  obtain ⟨a', h', fl', x'⟩ := s'
  simp only [eraseFlag, SessionState.mk.injEq] at hs
  obtain ⟨rfl, rfl, -, rfl⟩ := hs
  rcases t with (t | ((tree | x) | (_ | state)))
  · simp only [mpcImpl, StateT.run_lift, map_bind, map_pure, eraseFlag]
    exact LawEq.refl _ _
  · exact sessionRequest_erase up hash F mode D sessions prog monitor monitor' A.net tree
      a h fl fl' x
  · simp only [mpcImpl, mpcAuxRequest, StateT.run_bind, StateT.run_get, pure_bind, StateT.run_lift,
      publicRoles, StateT.run_set, StateT.run_pure, map_bind, map_pure, bind_assoc, eraseFlag]
    exact LawEq.refl _ _
  · simp only [mpcImpl, eraseFlag]
    exact LawEq.refl _ _
  · simp only [mpcImpl, eraseFlag]
    exact LawEq.refl _ _

/-- A step of `deliveredImpl` has one law without the flag for each two monitors and each two
states that differ only in the flag. -/
private theorem deliveredImpl_erase (up : ∀ w w', good w → w ≤ w' → good w')
    (hash : Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (F : MpcFamily C) (mode : ReshareMode) (D : Coalition C) (sessions : ℕ)
    (prog : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (monitor monitor' : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
      OracleComp (unifSpec + StreamWorld HashSpec C) Bool)
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (t : ((unifSpec + StreamWorld HashSpec C) +
      ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s s' : SessionState F A.net.State X.State) (hs : eraseFlag s = eraseFlag s') :
    LawEq good
      ((fun p => (p.1, eraseFlag p.2)) <$>
        (deliveredImpl publicRoles hash mode D sessions prog monitor A t).run s)
      ((fun p => (p.1, eraseFlag p.2)) <$>
        (deliveredImpl publicRoles hash mode D sessions prog monitor' A t).run s') := by
  have other := mpcImpl_erase up hash F mode D sessions prog monitor monitor' A
  rcases t with (t | ((tree | x) | (_ | state)))
  · exact other _ s s' hs
  · obtain ⟨a, h, fl, x⟩ := s
    obtain ⟨a', h', fl', x'⟩ := s'
    simp only [eraseFlag, SessionState.mk.injEq] at hs
    obtain ⟨rfl, rfl, -, rfl⟩ := hs
    exact deliveredRequest_erase up hash F mode D sessions prog monitor monitor' A.net tree
      a h fl fl' x
  · exact other _ s s' hs
  · exact other _ s s' hs
  · exact other _ s s' hs

end Erase

/-- Games after a common first phase have equal acceptance when their handlers have one law
without the flag. -/
private theorem prEvent_guess_eq_of_erase {γ S κ I : Type} {spec : OracleSpec κ}
    (seed : OracleComp (unifSpec + StreamWorld HashSpec C) γ)
    (impl : I → γ → QueryImpl spec (StateT S (OracleComp (unifSpec + StreamWorld HashSpec C))))
    (e : S → S) (idem : ∀ s, e (e s) = e s)
    (h : ∀ r i j t s s', e s = e s' →
      LawEq (fun _ => True) ((fun p => (p.1, e p.2)) <$> (impl i r t).run s)
        ((fun p => (p.1, e p.2)) <$> (impl j r t).run s'))
    (st : γ → S) (main : OracleComp spec Bool) (i j : I) (w : World HashSpec C) :
    Pr{let b ← law (seed >>= fun r => (·.1) <$> (simulateQ (impl i r) main).run (st r)) w}[b = true] =
      Pr{let b ← law (seed >>= fun r => (·.1) <$> (simulateQ (impl j r) main).run (st r)) w}[b = true] := by
  have key : LawEq (fun _ => True)
      (seed >>= fun r => (·.1) <$> (simulateQ (impl i r) main).run (st r))
      (seed >>= fun r => (·.1) <$> (simulateQ (impl j r) main).run (st r)) := by
    refine LawEq.bind (fun _ _ _ _ => trivial) (LawEq.refl _ _) fun r => ?_
    have run := LawEq.simulateQ_run_erase (fun _ _ _ _ => trivial) (fun i => impl i r) e idem (h r)
      main i j (st r) (st r) rfl
    have split : ∀ k, (·.1) <$> (simulateQ (impl k r) main).run (st r) =
        ((fun p => (p.1, e p.2)) <$> (simulateQ (impl k r) main).run (st r)) >>= fun p => pure p.1 :=
      fun k => by rw [bind_pure_comp, Functor.map_map]
    rw [split, split]
    exact LawEq.bind_left run _
  have law_eq := key Bool pure w (fun b => b = true) trivial
  simpa only [bind_pure] using law_eq

/-! ## `MpcDeliveryGap` -/

section Claims

variable [Field E] [Fintype E] [DecidableEq E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

omit [Fintype E] [DecidableEq E] in
/-- The real game has the same acceptance with the monitor `wrongOutput`. -/
private theorem streamAccepts_mpcGame_wrongOutput (D : Coalition C)
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X) :
    streamAccepts (baseCache Th)
        (mpcGame F (hiddenHash (romHash C aes) D) K mode D sessions A) =
      streamAccepts (baseCache Th) ((·.1) <$> mpcGameRun F (hiddenHash (romHash C aes) D) K mode D sessions A (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D)) := by
  have key := prEvent_guess_eq_of_erase (seedPhase (hiddenHash (romHash C aes) D) D A.net)
    (fun monitor r => mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D
      sessions (localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode session i (committed r.2.2 r.2.1 i)) monitor A)
    eraseFlag (fun _ => rfl)
    (fun _ monitor monitor' t s s' hs => mpcImpl_erase (fun _ _ _ _ => trivial) _ F
      mode D sessions _ monitor monitor' A t s s' hs)
    (fun r => seedGenState D r.1 r.2.1 r.2.2 X.init) A.main noMonitor
    (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D) (baseCache Th, ∅)
  unfold mpcGame mpcGameRun
  rw [streamAccepts_eq_world, streamAccepts_eq_world, map_bind, map_bind]
  exact congrArg ENNReal.toReal key

omit [Fintype E] [DecidableEq E] in
/-- The delivered game has the same acceptance with the monitor `wrongOutput`. -/
private theorem streamAccepts_deliveredGame_wrongOutput (D : Coalition C)
    {X : MpcAux (StreamWorld HashSpec C) F} (A : MpcAdversary (StreamWorld HashSpec C) F E X) :
    streamAccepts (baseCache Th)
        (mpcDeliveredGame F (hiddenHash (romHash C aes) D) K mode D sessions A) =
      streamAccepts (baseCache Th) ((·.1) <$> deliveredGameRun (hiddenHash (romHash C aes) D) K
        F mode D sessions A (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D)) := by
  have key := prEvent_guess_eq_of_erase (seedPhase (hiddenHash (romHash C aes) D) D A.net)
    (fun monitor r => deliveredImpl publicRoles (hiddenHash (romHash C aes) D) mode D
      sessions (localSessionParties fun session i => sessionParty F (hiddenHash (romHash C aes) D) K mode session i (committed r.2.2 r.2.1 i)) monitor A)
    eraseFlag (fun _ => rfl)
    (fun _ monitor monitor' t s s' hs => deliveredImpl_erase (fun _ _ _ _ => trivial) _ F
      mode D sessions _ monitor monitor' A t s s' hs)
    (fun r => seedGenState D r.1 r.2.1 r.2.2 X.init) A.main noMonitor
    (wrongOutput (F := F) (hiddenHash (romHash C aes) D).toHash D) (baseCache Th, ∅)
  unfold mpcDeliveredGame deliveredGameRun
  rw [streamAccepts_eq_world, streamAccepts_eq_world, map_bind]
  exact congrArg ENNReal.toReal key

omit [Fintype E] [DecidableEq E] in
/-- The probability that the fault game accepts bounds the difference between the real and
delivered games. -/
private theorem mpcDeliveryGap : MpcDeliveryGap aes Th K F mode sessions := by
  intro D X A
  rw [streamAccepts_mpcGame_wrongOutput, streamAccepts_deliveredGame_wrongOutput]
  exact guessGap_wrongOutput aes Th K F mode D sessions A.liftStreams

omit [DecidableEq E] in
/-- `MpcSecurityHidden` from the delivered form of `mpcEmulationHidden` and `MpcCorrectnessHidden`. -/
theorem MpcSecurityHidden.of_mpcDeliveredEmulation_correct (law : HiddenPartiesLawEq aes Th K F mode)
    (emulation : mpcDeliveredEmulation aes Th K F mode sessions)
    (correct : MpcCorrectnessHidden F aes Th K mode sessions) :
    MpcSecurityHidden F aes Th K mode sessions :=
  MpcSecurityHidden.of_mpcDeliveredEmulation aes Th K F mode sessions law
    (mpcDeliveryGap aes Th K F mode sessions) emulation correct

end Claims

end ThresholdLeanXmss.Mpc

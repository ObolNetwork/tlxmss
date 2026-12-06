module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.SeedFree

/-!
# The count of one step after the seed generation

A step of `main` calls the cells of the seed generation only in the rounds of the adversary, in a
hash call of `main` and in the answers of `Aux`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec

attribute [local instance] Classical.propDecidable

attribute [local irreducible] LAYER_HEIGHT MAX_RANDOMIZER_TRIALS

section Walk

variable {κ κ' σ : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}

/-- A decrease in state potential pays for additional calls in a simulation. Summing over the
queries bounds the total by the initial potential plus the budgets for the two counted query
types. -/
theorem isQueryBoundP_simulateQ_run_potential (impl : QueryImpl spec (StateT σ (OracleComp spec')))
    (q : κ' → Prop) (p₁ p₂ : κ → Prop) (a : ℕ) (Φ : σ → ℕ)
    (step : ∀ t s, ∃ c ≤ Φ s + ((if p₁ t then 1 else 0) + if p₂ t then a else 0),
      IsQueryBoundP ((impl t).run s) q c ∧ ∀ out ∈ support ((impl t).run s),
        Φ out.2 ≤ Φ s + ((if p₁ t then 1 else 0) + if p₂ t then a else 0) - c) {β : Type} :
    ∀ (oa : OracleComp spec β) (n₁ n₂ : ℕ) (s : σ), IsQueryBoundP oa p₁ n₁ →
      IsQueryBoundP oa p₂ n₂ → IsQueryBoundP ((simulateQ impl oa).run s) q (Φ s + n₁ + n₂ * a) := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure b => exact fun _ _ _ _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n₁ n₂ s h₁ h₂
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    obtain ⟨c, hc, hrun, hsupp⟩ := step t s
    have e : (simulateQ impl (liftM (OracleSpec.query t) >>= k)).run s =
        (impl t).run s >>= fun out => (simulateQ impl (k out.1)).run out.2 := by
      simp
    rw [e]
    set m₁ := if p₁ t then n₁ - 1 else n₁
    set m₂ := if p₂ t then n₂ - 1 else n₂
    refine (isQueryBoundP_bind (n := c)
      (m := Φ s + ((if p₁ t then 1 else 0) + if p₂ t then a else 0) - c + m₁ + m₂ * a) hrun
      fun out hout => (ih out.1 m₁ m₂ out.2 (h₁.2 out.1) (h₂.2 out.1)).mono ?_).mono ?_
    · have := hsupp out hout
      omega
    · have l₁ : (if p₁ t then 1 else 0) + m₁ ≤ n₁ := by
        by_cases hp : p₁ t
        · simp only [m₁, hp, ite_true]
          have := h₁.1.resolve_left (not_not.2 hp)
          omega
        · simp [m₁, hp]
      have l₂ : (if p₂ t then a else 0) + m₂ * a ≤ n₂ * a := by
        by_cases hp : p₂ t
        · simp only [m₂, hp, ite_true]
          obtain ⟨m, hm⟩ : ∃ m, n₂ = m + 1 := ⟨n₂ - 1, by have := h₂.1.resolve_left (not_not.2 hp); omega⟩
          subst hm
          rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
          omega
        · simp [m₂, hp]
      omega

end Walk

section Request

variable {ι : Type} {hs : OracleSpec ι} {C : Committee} {E : Type}
  (hash : Hash C (OracleComp (unifSpec + hs))) (F : MpcFamily C) (mode : ReshareMode)
  (D : Coalition C) (sessions : ℕ)
  (program : ℕ → F.Request → OracleComp (unifSpec + hs) (C.Party → PartyM hs C E RealSpec F.Out))
  (monitor : (C.Party → Option (Tsig.Keys C)) → F.Request → (C.Party → Option F.Out) →
    OracleComp (unifSpec + hs) Bool)

/-- A request above the limit `sessions` returns at once. -/
theorem sessionRequest_run_of_not_lt {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) (h : ¬ s.held.kept.length < sessions) :
    (sessionRequest publicRoles hash mode D sessions program monitor net tree).run s =
      pure (fun _ => none, s) := by
  unfold sessionRequest
  simp [h]

/-- A request above the limit `sessions` makes no call. -/
theorem sessionRequest_bound_of_not_lt {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) (h : ¬ s.held.kept.length < sessions) (p : (unifSpec + hs).Domain → Prop) :
    IsQueryBoundP ((sessionRequest publicRoles hash mode D sessions program monitor
      net tree).run s) p 0 := by
  rw [sessionRequest_run_of_not_lt hash F mode D sessions program monitor net tree s h]
  exact isQueryBoundP_pure _ _ _

/-- A request above the limit `sessions` keeps the state. -/
theorem sessionRequest_state_of_not_lt {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) (h : ¬ s.held.kept.length < sessions) :
    ∀ out ∈ support ((sessionRequest publicRoles hash mode D sessions program
        monitor net tree).run s), out.2 = s := by
  intro out hout
  rw [sessionRequest_run_of_not_lt hash F mode D sessions program monitor net tree s h,
    mem_support_pure_iff] at hout
  rw [hout]

/-- A request below the limit `sessions` adds one kept ceremony. -/
theorem sessionRequest_kept {α : Type} (net : NetAdversary hs C E) (tree : F.Request)
    (s : SessionState F net.State α) (h : s.held.kept.length < sessions) :
    ∀ out ∈ support ((sessionRequest publicRoles hash mode D sessions program
        monitor net tree).run s), out.2.held.kept.length = s.held.kept.length + 1 := by
  intro out hout
  unfold sessionRequest at hout
  simp [h] at hout
  obtain ⟨_, -, _, _, -, ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ | ⟨-, _, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩⟩ := hout <;>
    simp

end Request

section Support

/-- Each result of a deterministic final step lies in the image of that step. -/
theorem exists_eq_of_mem_support_bind_pure {κ α β : Type} {spec : OracleSpec κ}
    (x : OracleComp spec α) (f : α → β) {y : β} (h : y ∈ support (x >>= fun a => pure (f a))) :
    ∃ a, y = f a := by
  rw [mem_support_bind_iff] at h
  obtain ⟨a, -, ha⟩ := h
  exact ⟨a, by simpa using ha⟩

variable {C : Committee} {E : Type} [Field E] [Algebra Bit E] (K : Constants C E) (aes : Aes)
  (D : Coalition C) (F : MpcFamily C) (mode : ReshareMode)

-- The explicit shifts keep the seed samplers folded during the equality check.
private theorem emulatedSessionParties_eq (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request) :
    emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds keys
      session tree = (do
      let shifts ← (F.program (gameParam D keys) tree).shifts (hiddenHash (romHash C aes) D).toHash dealer seeds F.start
      pure fun i => emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D
        shifts session i (keys i) tree) := rfl

/-- A result of a draw of the shifts and then `pure` is the programs `emulatedSessionParty` at some
shifts. -/
private theorem exists_shifts_of_mem_support_bind (session : ℕ) (keys : C.Party → Option (Tsig.Keys C))
    (tree : F.Request) (X : OracleComp (unifSpec + StreamWorld HashSpec C) (List (List Bit)))
    {parties : C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out}
    (hp : parties ∈ support (do
      let shifts ← X
      pure fun i => emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D
        shifts session i (keys i) tree)) :
    ∃ shifts, parties = fun i => emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts session i (keys i) tree :=
  exists_eq_of_mem_support_bind_pure _ _ hp

/-- A result of an emulated ceremony is the programs `emulatedSessionParty` at some shifts. -/
private theorem exists_shifts_of_mem_support (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request)
    {parties : C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out}
    (hp : parties ∈ support (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode D dealer seeds keys session tree)) :
    ∃ shifts, parties = fun i => emulatedSessionParty F (hiddenHash (romHash C aes) D) K mode D shifts session i (keys i) tree := by
  rw [emulatedSessionParties_eq] at hp
  exact exists_shifts_of_mem_support_bind K aes D F mode session keys tree _ hp

/-- The programs of an emulated ceremony call no cell of the seed generation. -/
theorem emulatedSessionParties_parties_seedGenFree (dealer seeds : C.Term → Seed)
    (keys : C.Party → Option (Tsig.Keys C)) (session : ℕ) (tree : F.Request) :
    ∀ parties ∈ support (emulatedSessionParties F (hiddenHash (romHash C aes) D) K mode
        D dealer seeds keys session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C))
        0 := by
  intro parties hp j _
  obtain ⟨shifts, rfl⟩ := exists_shifts_of_mem_support K aes D F mode dealer seeds keys
    session tree hp
  exact emulatedSessionParty_seedGenFree K aes D F mode
    (seedGenFreeSteps K mode aes) shifts session j (keys j) tree

end Support

section Lift

variable {C : Committee} {E : Type}

/-- Coins call no cell of the seed generation. -/
theorem liftComp_seedGenFree {β : Type} (x : ProbComp β) :
    IsQueryBoundP (liftComp x (unifSpec + StreamWorld HashSpec C))
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0 :=
  (isQueryBoundP_liftM_isRight x).of_imp fun t ht => by
    rcases t with _ | _
    · exact (ht : False).elim
    · rfl

/-- A simulation whose answer to a query at `p` makes at most one call at `q`, and to each other
query no call, keeps a bound of the calls. -/
theorem isQueryBoundP_simulateQ_of_step {κ κ' β : Type} {spec : OracleSpec κ} {spec' : OracleSpec κ'}
    (impl : QueryImpl spec (OracleComp spec')) (p : κ → Prop) (q : κ' → Prop)
    (step : ∀ t, IsQueryBoundP (impl t) q (if p t then 1 else 0)) :
    ∀ (oa : OracleComp spec β) (n : ℕ), IsQueryBoundP oa p n → IsQueryBoundP (simulateQ impl oa) q n := by
  intro oa
  induction oa using OracleComp.inductionOn with
  | pure a => exact fun _ _ => isQueryBoundP_pure _ _ _
  | query_bind t k ih =>
    intro n h
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_query_bind]
    change IsQueryBoundP (impl t >>= fun u => simulateQ impl (k u)) q n
    refine (isQueryBoundP_bind (step t) fun u _ => ih u _ (h.2 u)).mono ?_
    by_cases hp : p t
    · have := h.1.resolve_left (not_not.2 hp)
      simp only [hp, ite_true]
      omega
    · simp [hp]

variable {F : MpcFamily C} in
/-- The budget of the hash calls of `main` holds in the world with the stream oracle. -/
theorem liftStreams_mainHash_bound {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    {n : ℕ} (h : IsQueryBoundP A.main (IsMpcMainHash HashSpec F X A.net.State) n) :
    IsQueryBoundP A.liftStreams.main
      (IsMpcMainHash (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State) n := by
  unfold MpcAdversary.liftStreams
  refine isQueryBoundP_simulateQ_of_step _ (IsMpcMainHash HashSpec F X A.net.State) _ (fun t => ?_) A.main n h
  rcases t with (m | x) | t
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsMpcMainHash]
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

variable {F : MpcFamily C} in
/-- The budget of the queries of `main` to `Aux` holds in the world with the stream oracle. -/
theorem liftStreams_auxQuery_bound {X : MpcAux HashSpec F} (A : MpcAdversary HashSpec F E X)
    {n : ℕ} (h : IsQueryBoundP A.main (IsMpcAuxQuery HashSpec F X A.net.State) n) :
    IsQueryBoundP A.liftStreams.main
      (IsMpcAuxQuery (StreamWorld HashSpec C) F X.liftStreams A.liftStreams.net.State) n := by
  unfold MpcAdversary.liftStreams
  refine isQueryBoundP_simulateQ_of_step _ (IsMpcAuxQuery HashSpec F X A.net.State) _ (fun t => ?_) A.main n h
  rcases t with (m | x) | ((tree | x) | t)
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => by simp [IsMpcAuxQuery]
  · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (h : False).elim

/-- A bound on the hash calls of the network adversary bounds its calls of a cell of the seed
generation in the world with the stream oracle. -/
theorem liftStreams_netHash_bound {α : Type} {oa : OracleComp (unifSpec + HashSpec) α} {n : ℕ}
    (h : IsQueryBoundP oa (IsNetHash HashSpec) n) :
    IsQueryBoundP (Dkg.liftStreams (C := C) oa) (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C))
      n :=
  liftStreams_bound (h.of_imp fun t ht => by
    rcases t with _ | _
    · exact (ht : False).elim
    · trivial)

end Lift

section Main

variable {C : Committee} {E : Type} (aes : Aes) (D : Coalition C) (F : MpcFamily C)
  (mode : ReshareMode) (sessions : ℕ)

/-- A hash query and an auxiliary query use their respective budgets for seed generation cells. A
ceremony charges its adversary rounds and spends one session. The state cell makes no such query.
-/
theorem mpcImpl_seedGenStep {X : MpcAux (StreamWorld HashSpec C) F} (sep : F.Separated)
    (A : MpcAdversary (StreamWorld HashSpec C) F E X)
    (program : ℕ → F.Request → OracleComp (unifSpec + StreamWorld HashSpec C)
      (C.Party → PartyM (StreamWorld HashSpec C) C E RealSpec F.Out))
    (hprogram : ∀ session tree, IsQueryBoundP (program session tree)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) 0)
    (hparties : ∀ session tree, ∀ parties ∈ support (program session tree), ∀ j, j ∉ D.1 →
      IsQueryBoundP (parties j).run (PartyCounted (hs := HashSpec) (C := C) (E := E) (SeedGenCell C))
        0)
    (step answer : ℕ)
    (hr : ∀ state sent, IsQueryBoundP (A.net.round state sent)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) step)
    (hanswer : ∀ held state x, IsQueryBoundP (X.answer held state x)
      (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) answer)
    (Φ : SessionState F A.net.State X.State → ℕ)
    (hΦ : ∀ s, Φ s = (sessions - s.held.kept.length) * ((F.fuel mode + 1) * step))
    (t : ((unifSpec + StreamWorld HashSpec C) + ((SessionSpec F + X.spec) + StateSpec A.net.State)).Domain)
    (s : SessionState F A.net.State X.State) :
    ∃ c ≤ Φ s + ((if IsMpcMainHash (StreamWorld HashSpec C) F X A.net.State t then 1 else 0) +
        if IsMpcAuxQuery (StreamWorld HashSpec C) F X A.net.State t then answer else 0),
      IsQueryBoundP ((mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D
          sessions program noMonitor A t).run s)
        (WorldCounted (hs := HashSpec) (C := C) (SeedGenCell C)) c ∧
      ∀ out ∈ support ((mpcImpl publicRoles (hiddenHash (romHash C aes) D) mode D
          sessions program noMonitor A t).run s),
        Φ out.2 ≤ Φ s + ((if IsMpcMainHash (StreamWorld HashSpec C) F X A.net.State t then 1 else 0) +
          if IsMpcAuxQuery (StreamWorld HashSpec C) F X A.net.State t then answer else 0) - c := by
  rcases t with (n | x) | ((tree | x) | (_ | state))
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · simp only [mpcImpl, publicRoles, StateT.run_lift, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inl fun h => h, fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [mpcImpl, publicRoles, StateT.run_lift, mem_support_bind_iff] at hout
      obtain ⟨u, -, hu⟩ := hout
      rw [mem_support_pure_iff] at hu
      subst hu
      simp [IsMpcMainHash, IsMpcAuxQuery]
  · refine ⟨1, ?_, ?_, fun out hout => ?_⟩
    · simp [IsMpcMainHash, IsMpcAuxQuery]
    · simp only [mpcImpl, publicRoles, StateT.run_lift, isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr Nat.one_pos, fun _ => isQueryBoundP_pure _ _ _⟩
    · simp only [mpcImpl, publicRoles, StateT.run_lift, mem_support_bind_iff] at hout
      obtain ⟨u, -, hu⟩ := hout
      rw [mem_support_pure_iff] at hu
      subst hu
      simp [IsMpcMainHash, IsMpcAuxQuery]
  · by_cases h : s.held.kept.length < sessions
    · refine ⟨(F.fuel mode + 1) * step, ?_,
        sessionRequest_seedGenCount aes D F sep mode sessions program hprogram hparties
          A.net step hr tree s, fun out hout => ?_⟩
      · obtain ⟨k, hk⟩ : ∃ k, sessions - s.held.kept.length = k + 1 :=
          ⟨sessions - s.held.kept.length - 1, by omega⟩
        simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ, hk, Nat.add_mul, one_mul]
        simp
      · simp only [mpcImpl] at hout
        have hkept := sessionRequest_kept (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A.net tree s h out hout
        obtain ⟨k, hk, hk'⟩ : ∃ k, sessions - s.held.kept.length = k + 1 ∧
            sessions - (s.held.kept.length + 1) = k :=
          ⟨sessions - s.held.kept.length - 1, by omega, by omega⟩
        simp only [IsMpcMainHash, IsMpcAuxQuery, hΦ, hkept, hk, hk', Nat.add_mul, one_mul]
        simp
    · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
      · exact sessionRequest_bound_of_not_lt (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A.net tree s h _
      · rw [sessionRequest_state_of_not_lt (hiddenHash (romHash C aes) D) F mode D
          sessions program noMonitor A.net tree s h out hout]
        omega
  · refine ⟨answer, ?_, ?_, fun out hout => ?_⟩
    · simp [IsMpcMainHash, IsMpcAuxQuery]
    · simp only [mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_lift, bind_assoc]
      refine (isQueryBoundP_bind (hanswer _ _ _) fun _ _ => ?_).mono (Nat.add_zero _).le
      simp
    · simp only [mpcImpl, mpcAuxRequest, publicRoles, StateT.run_bind, StateT.run_get, pure_bind,
        StateT.run_lift, bind_assoc] at hout
      simp only [mem_support_bind_iff] at hout
      obtain ⟨a, -, ha⟩ := hout
      simp at ha
      subst ha
      simp [hΦ, IsMpcMainHash, IsMpcAuxQuery]
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact isQueryBoundP_pure _ _ _
    · simp [mpcImpl] at hout
      subst hout
      simp
  · refine ⟨0, Nat.zero_le _, ?_, fun out hout => ?_⟩
    · exact isQueryBoundP_pure _ _ _
    · simp [mpcImpl] at hout
      subst hout
      simp [hΦ]

end Main

end ThresholdLeanXmss.Mpc

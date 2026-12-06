module

public import ThresholdLeanXmssDkg.Proofs.SeedGeneration.Coupling.TableProbability

/-!
# The log of the ideal game

In the ideal game of `commitEncoding`, a public call of `setupEnc` is a logged call of the
adversary, and a derivation does not change the public cache.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Dkg.TreeGeneration.Signing

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Mpc ThresholdLeanXmss.Dkg.TreeGeneration
open ThresholdLeanXmss.Dkg
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {C : Committee} {E : Type}

section Bound

variable (D : Coalition C)

/-- Each input of the public cache is in the log. -/
private def CacheLogged (s : TableState C) (st : SecretEncoding.SplitCache HashSpec (HonestPair D) HashOutput) : Prop :=
  ∀ x : HashInput, (st.1 x).isSome → ∃ e ∈ s.log, e.1 = x

/-- In the ideal game a computation of the hidden-seed program keeps `CacheLogged` and adds at
most `n` log entries. -/
private def LogBound {α : Type} (x : StateT (TableState C) (OracleComp (EncSpec D)) α) (n : ℕ) : Prop :=
  ∀ s st, CacheLogged D s st → ∀ z ∈ support ((simulateQ
      (SecretEncoding.idealImpl HashSpec (HonestPair D) HashOutput) (x.run s)).run st),
    CacheLogged D z.1.2 z.2 ∧ z.1.2.log.length ≤ s.log.length + n

variable {D}

private theorem LogBound.pure {α : Type} (a : α) (n : ℕ) : LogBound D (pure a) n := by
  intro s st hs z hz
  simp only [StateT.run_pure, simulateQ_pure, StateT.run_pure, support_pure,
    Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨hs, Nat.le_add_right _ _⟩

private theorem LogBound.mono {α : Type} {x : StateT (TableState C) (OracleComp (EncSpec D)) α} {n m : ℕ}
    (h : LogBound D x n) (hnm : n ≤ m) : LogBound D x m := fun s st hs z hz =>
  ⟨(h s st hs z hz).1, (h s st hs z hz).2.trans (by omega)⟩

private theorem LogBound.bind {α β : Type} {x : StateT (TableState C) (OracleComp (EncSpec D)) α}
    {f : α → StateT (TableState C) (OracleComp (EncSpec D)) β} {n m : ℕ}
    (hx : LogBound D x n) (hf : ∀ a, LogBound D (f a) m) : LogBound D (x >>= f) (n + m) := by
  intro s st hs z hz
  simp only [StateT.run_bind, simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at hz
  obtain ⟨w, hw, hz⟩ := hz
  obtain ⟨hw1, hw2⟩ := hx s st hs w hw
  obtain ⟨hz1, hz2⟩ := hf w.1.1 w.1.2 w.2 hw1 z hz
  exact ⟨hz1, by omega⟩

private theorem LogBound.sequenceFin {α : Type} :
    ∀ {k : ℕ} {xs : Fin k → StateT (TableState C) (OracleComp (EncSpec D)) α},
      (∀ i, LogBound D (xs i) 0) → LogBound D (OverPermutation.sequenceFin xs) 0
  | 0, _, _ => LogBound.pure _ _
  | _ + 1, _, h => ((h 0).bind fun _ => (LogBound.sequenceFin fun i => h i.succ).bind fun _ =>
      LogBound.pure _ 0).mono (by omega)

private theorem LogBound.mapM {α β : Type} {f : α → StateT (TableState C) (OracleComp (EncSpec D)) β}
    (h : ∀ a, LogBound D (f a) 0) : ∀ l : List α, LogBound D (l.mapM f) 0
  | [] => by simpa using LogBound.pure (D := D) ([] : List β) 0
  | a :: l => by
    simp only [List.mapM_cons]
    exact ((h a).bind fun _ => (LogBound.mapM h l).bind fun _ => LogBound.pure _ 0).mono (by omega)

private theorem LogBound.log : LogBound D ((fun s => s.log) <$> get) 0 := by
  intro s st hs z hz
  simp only [StateT.run_map, StateT.run_get, map_pure, simulateQ_pure, StateT.run_pure,
    support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨hs, Nat.le_add_right _ _⟩

/-- A derivation does not change the public cache or the log. -/
private theorem LogBound.derive {β : Type} (g : HashOutput → β) (x : HonestPair D) :
    LogBound D (StateT.lift (g <$> query (spec := EncSpec D) (.inr x))) 0 := by
  intro s st hs z hz
  simp only [StateT.run_lift, simulateQ_bind, simulateQ_map, simulateQ_HasQuery_query, simulateQ_pure,
    StateT.run_bind, StateT.run_map, mem_support_bind_iff, support_map, Set.mem_image] at hz
  obtain ⟨w, ⟨u, hu, rfl⟩, hz⟩ := hz
  have hst : u.2.1 = st.1 := by
    by_cases h : st.2 x = none
    · rw [SecretEncoding.idealImpl_run_derive_none h, support_map] at hu
      obtain ⟨v, -, rfl⟩ := hu
      rfl
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
      rw [SecretEncoding.idealImpl_run_derive_some hv, support_pure, Set.mem_singleton_iff] at hu
      rw [hu]
  simp only [StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  subst hz
  exact ⟨fun y hy => hs y (hst ▸ hy), Nat.le_add_right _ _⟩

/-- A coin call of the adversary changes neither the public cache nor the log. -/
private theorem LogBound.coin (m : ℕ) : LogBound D (encCall D true (.inl m)) 0 := by
  intro s st hs z hz
  simp only [encCall, StateT.run_lift, simulateQ_bind, simulateQ_HasQuery_query,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  simp only [SecretEncoding.idealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
  obtain ⟨u, -, rfl⟩ := hw
  exact ⟨hs, Nat.le_add_right _ _⟩

/-- A hash call of the adversary adds at most its input to the public cache, and logs it when
it is a setup input. -/
private theorem LogBound.hash (x : HashInput) : LogBound D (encCall D true (.inr x)) 1 := by
  intro s st hs z hz
  by_cases hset : ∃ q : SetupQuery C, setupBytes q = x
  · simp only [encCall, hset, ↓reduceIte, StateT.run_bind, StateT.run_lift, StateT.run_modify,
      StateT.run_pure, simulateQ_bind, simulateQ_HasQuery_query, simulateQ_pure, bind_assoc,
      pure_bind, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simp only [SecretEncoding.idealImpl, StateT.run_mk, support_map, Set.mem_image] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    refine ⟨fun y hy => ?_, by simp⟩
    rcases randomOracle_run_isSome x st.1 v hv y hy with hold | rfl
    · obtain ⟨e, he, hex⟩ := hs y hold
      exact ⟨e, List.mem_append_left _ he, hex⟩
    · exact ⟨(y, v.1), by simp, rfl⟩
  · simp only [encCall, hset, ↓reduceIte, StateT.run_mk, simulateQ_bind, simulateQ_pure,
      StateT.run_bind, SecretEncoding.run_simulateQ_idealImpl_liftM, bind_map_left, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨w, -, rfl⟩ := hz
    exact ⟨hs, Nat.le_add_right _ _⟩

/-- In the ideal game a computation of the adversary with at most `n` hash calls keeps
`CacheLogged` and adds at most `n` log entries. -/
private theorem logBound_encStream {α : Type} (oa : OracleComp (unifSpec + HashSpec) α) (n : ℕ)
    (h : IsQueryBoundP oa (IsNetHash HashSpec) n) :
    LogBound D (simulateQ (encStream D true) (liftStreams (C := C) oa)) n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure a => simpa [liftStreams] using LogBound.pure (D := D) a n
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    unfold liftStreams at ih ⊢
    rw [simulateQ_query_bind, simulateQ_bind]
    rcases t with m | x
    · have hk := (LogBound.coin (D := D) m).bind fun u => ih u n (by simpa [IsNetHash] using h.2 u)
      simpa [simulateQ_spec_query, encStream] using hk
    · have hn : 0 < n := h.1.resolve_left (by simp [IsNetHash])
      have hk := (LogBound.hash (D := D) x).bind fun u => ih u (n - 1)
        (by simpa [IsNetHash] using h.2 u)
      simpa [simulateQ_spec_query, encStream] using hk.mono (show 1 + (n - 1) ≤ n by omega)

end Bound

section Program

variable (D : Coalition C)

/-- The log of `setupEnc` grows by at most one entry for each hash call of the adversary. -/
private theorem logBound_setupEnc (A : NetAdversary HashSpec C E) (start step : ℕ)
    (hstart : IsQueryBoundP A.start (IsNetHash HashSpec) start)
    (hround : ∀ state sent, IsQueryBoundP (A.round state sent) (IsNetHash HashSpec) step) :
    LogBound D (setupEnc D (liftNet A)) (start + step) := by
  refine ((logBound_encStream A.start start hstart).bind fun state =>
    ((LogBound.sequenceFin fun i => ?_).bind fun commitments =>
      ((logBound_encStream _ step (hround _ _)).bind fun r =>
        (LogBound.log.bind fun log => LogBound.pure _ 0)))).mono (by omega)
  by_cases hi : i ∈ D.1
  · simp only [hi, ↓reduceDIte]
    exact LogBound.pure _ 0
  · simp only [hi, ↓reduceDIte]
    exact LogBound.mapM (fun j => LogBound.derive _ _) _

/-- The log that `setupEnc` returns is the log of its last state. -/
private theorem setupEnc_output_log (A : NetAdversary (StreamWorld HashSpec C) C E) (s : TableState C)
    (st : SecretEncoding.SplitCache HashSpec (HonestPair D) HashOutput)
    (z : ((List (HashInput × HashOutput) × (C.Party → C.Party → Option (Msg E))) × TableState C) ×
      SecretEncoding.SplitCache HashSpec (HonestPair D) HashOutput)
    (hz : z ∈ support ((simulateQ (SecretEncoding.idealImpl HashSpec (HonestPair D) HashOutput)
      ((setupEnc D A).run s)).run st)) : z.1.1.1 = z.1.2.log := by
  have heq : setupEnc D A = (simulateQ (encStream D true) A.start >>= fun state =>
      OverPermutation.sequenceFin (fun i => if hi : i ∈ D.1 then pure [] else
        C.parties.mapM fun j => StateT.lift (seedOfOutput <$> query (spec := EncSpec D)
          (.inr ⟨(i, j), hi⟩))) >>= fun commitments =>
        simulateQ (encStream D true) (A.round state fun c i =>
          if c ∈ D.1 ∧ i ∉ D.1 then commitOutbox i (commitments i) c else none)) >>= fun r =>
      (fun s => s.log) <$> get >>= fun log => pure (log, r.2) := by
    simp only [setupEnc, bind_assoc]
  rw [heq] at hz
  simp only [StateT.run_bind, simulateQ_bind, mem_support_bind_iff, StateT.run_map, StateT.run_get,
    map_pure, pure_bind, simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨w, -, rfl⟩ := hz
  rfl

variable (circuits : RowCircuits) (settings : Settings) (ceremonies : ℕ)

/-- The ideal setup log covers the public cache and has at most the adversary's query budget in
entries. -/
theorem setupEncLogged : SetupEncLogged circuits settings ceremonies (C := C) (E := E) := by
  intro D A q hq cache z hz
  obtain ⟨start, step, main, hsum, hstart, hround, -⟩ := hq
  have hrounds : 1 ≤ ceremonyRounds C circuits settings ceremonies :=
    Nat.le_add_right_of_le (Nat.le_add_left 1 _)
  have hq' : start + step ≤ q := by
    have hmul : step ≤ ceremonyRounds C circuits settings ceremonies * step :=
      Nat.le_mul_of_pos_left _ hrounds
    omega
  simp only [StateT.run'_eq, simulateQ_map, StateT.run_map, support_map, Set.mem_image] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have h0 : CacheLogged D ⟨cache, ∅, ∅, [], []⟩ (∅, ∅) := fun x hx => by simp at hx
  obtain ⟨hc, hl⟩ := logBound_setupEnc D A.net start step hstart hround _ _ h0 w hw
  have hout := setupEnc_output_log D (liftNet A.net) _ _ w hw
  simp only [List.length_nil, zero_add] at hl
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [hout]
    omega
  · simp only [hout]
    exact hc x hx

end Program

section Rare

variable [Field E] [Algebra Bit E]
variable (aes : Aes) (Th : HashInput → HashOutput) (K : Constants C E) (circuits : RowCircuits)
  (settings : Settings) (ceremonies : ℕ)

/-- When operator indices fit in a byte, the early-cell probability satisfies the setup bound. -/
theorem earlyCellRare (hn : C.n ≤ 256) : EarlyCellRare aes Th K circuits settings ceremonies :=
  earlyCellRare_of_logged aes Th K circuits settings ceremonies hn
    (setupEncLogged circuits settings ceremonies)

/-- When operator indices fit in a byte, the probability of conflicting writes satisfies the
setup bound. -/
theorem cellsCollideRare (hn : C.n ≤ 256) : CellsCollideRare aes Th K circuits settings ceremonies :=
  cellsCollideRare_of_logged aes Th K circuits settings ceremonies hn
    (setupEncLogged circuits settings ceremonies)

end Rare

end ThresholdLeanXmss.Dkg.TreeGeneration.Signing

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.Check.CheckTiming
public import ThresholdLeanXmssDkg.Proofs.Mpc.InputRel

/-!
# Tools for the closed game

A computation that calls only the hash oracles reads only cached values after it runs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg
open ThresholdLeanXmss.Mpc (Transports)
open EthLib.Cryptography EthLib.Cryptography.Xmss EthLib.Cryptography.Xmss.Constants
open EthLib.Cryptography.HashSig (HashSpec)
open OracleComp OracleSpec ENNReal

attribute [local instance] Classical.propDecidable

variable {ι : Type} [indexDecEq : DecidableEq ι] {hs : OracleSpec ι} [sampleRange : ∀ t, SampleableType (hs.Range t)]
  {C : Committee} {E : Type} {P : Type}

/-! ## Computations on the hash oracles -/

variable (hs) (C) in
/-- A query to the hash oracles of the proof world. -/
def IsWorldHash : (unifSpec + StreamWorld hs C).Domain → Prop
  | .inr (.inl _) => True
  | _ => False

variable (hs) in
/-- A query to the hash oracles, not a coin. -/
def IsHashOnly : (unifSpec + hs).Domain → Prop
  | .inr _ => True
  | .inl _ => False

/-- A hash call of the world caches its result and keeps the cache of the streams. -/
theorem worldHash_support {x : ι} {w : World hs C}
    {p : hs.Range x × World hs C}
    (h : p ∈ support ((worldImpl (C := C) (.inr (.inl x))).run w)) :
    p.2.2 = w.2 ∧ p.2.1 x = some p.1 := by
  have e : (worldImpl (C := C) (.inr (.inl x))).run w =
      (fun r => (r.1, (r.2, w.2))) <$> (hs.randomOracle x).run w.1 := rfl
  rw [e] at h
  cases hc : w.1 x with
  | none =>
    rw [QueryImpl.withCaching_run_none _ hc] at h
    simp only [support_map, Set.mem_image] at h
    obtain ⟨r, ⟨u, _, rfl⟩, rfl⟩ := h
    exact ⟨rfl, QueryCache.cacheQuery_self _ _ _⟩
  | some v =>
    rw [QueryImpl.withCaching_run_some _ hc] at h
    simp only [map_pure, support_pure, Set.mem_singleton_iff] at h
    subst h
    exact ⟨rfl, hc⟩

/-- A computation that calls only the hash oracles keeps the cache of the streams, and after it
runs it reads only cached values, with the same result. -/
theorem replays_of_allQueries {α : Type} {oa : OracleComp (unifSpec + StreamWorld hs C) α}
    (h : AllQueriesSatisfy oa (IsWorldHash hs C)) :
    ∀ (w : World hs C) (z : α × World hs C), z ∈ support ((simulateQ worldImpl oa).run w) →
      z.2.2 = w.2 ∧ Settled z.2 oa z.1 := by
  induction oa using OracleComp.inductionOn with
  | pure b =>
    intro w z hz
    rw [simulateQ_pure, StateT.run_pure] at hz
    simp only [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨rfl, Settled.of_pure _ _⟩
  | query_bind t k ih =>
    intro w z hz
    rw [allQueriesSatisfy_query_bind_iff] at h
    have split : ∀ w' : World hs C,
        (simulateQ worldImpl (liftM (OracleSpec.query t) >>= k)).run w' =
          (worldImpl t).run w' >>= fun p => (simulateQ worldImpl (k p.1)).run p.2 :=
      fun _ => by simp
    rw [split] at hz
    simp only [support_bind, Set.mem_iUnion] at hz
    obtain ⟨p, hp, hz⟩ := hz
    rcases t with n | x | x
    · exact (h.1 : False).elim
    · obtain ⟨hp2, hpx⟩ := worldHash_support hp
      obtain ⟨hz2, hset⟩ := ih p.1 (h.2 p.1) p.2 z hz
      have le : p.2 ≤ z.2 := run_support_le _ _ _ hz
      refine ⟨hz2.trans hp2, ?_⟩
      show (simulateQ worldImpl (liftM (OracleSpec.query (Sum.inr (Sum.inl x))) >>= k)).run z.2 =
        pure (z.1, z.2)
      rw [split]
      have hq : (worldImpl (C := C) (.inr (.inl x))).run z.2 = pure (p.1, z.2) := by
        have e : (worldImpl (C := C) (.inr (.inl x))).run z.2 =
            (fun r => (r.1, (r.2, z.2.2))) <$> (hs.randomOracle x).run z.2.1 := rfl
        rw [e, QueryImpl.withCaching_run_some _ (le.1 hpx), map_pure]
      rw [hq, pure_bind]
      exact hset
    · exact (h.1 : False).elim

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A computation with no coin, in the world with the stream oracle, calls only the hash
oracles. -/
theorem allQueries_liftStreams {α : Type} {oa : OracleComp (unifSpec + hs) α}
    (h : AllQueriesSatisfy oa (IsHashOnly hs)) :
    AllQueriesSatisfy (Dkg.liftStreams (C := C) oa) (IsWorldHash hs C) :=
  Dkg.allQueries_liftStreams h (fun _ hn => (show False from hn).elim) (fun _ _ => trivial)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A list of computations that call only the queries `Q`. -/
theorem allQueries_mapM {κ α β : Type} {spec : OracleSpec κ} {Q : κ → Prop}
    (f : α → OracleComp spec β) (hf : ∀ a, AllQueriesSatisfy (f a) Q) :
    ∀ l : List α, AllQueriesSatisfy (l.mapM f) Q
  | [] => allQueriesSatisfy_pure _ _
  | a :: l => by
    rw [List.mapM_cons]
    exact allQueriesSatisfy_bind (hf a) fun b =>
      allQueriesSatisfy_bind (allQueries_mapM f hf l) fun _ => allQueriesSatisfy_pure _ _

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A map keeps the queries. -/
theorem allQueries_map {κ α β : Type} {spec : OracleSpec κ} {Q : κ → Prop} {oa : OracleComp spec α}
    (f : α → β) (h : AllQueriesSatisfy oa Q) : AllQueriesSatisfy (f <$> oa) Q := by
  rw [map_eq_bind_pure_comp]
  exact allQueriesSatisfy_bind h fun _ => allQueriesSatisfy_pure _ _

variable (hs) (C) in
/-- The lanes and the PRF of a hash call only the hash oracles. -/
def HashOnly (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) : Prop :=
  (∀ input, AllQueriesSatisfy (hash.lanes input) (IsHashOnly hs)) ∧
    ∀ seed x, AllQueriesSatisfy (hash.prf seed x) (IsHashOnly hs)

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- The clear evaluation calls only the hash oracles, when the lanes and the PRF do. -/
theorem allQueries_clearFrom (hash : Tsig.Hash C (OracleComp (unifSpec + StreamWorld hs C)))
    (lanes : ∀ input, AllQueriesSatisfy (hash.lanes input) (IsWorldHash hs C))
    (prf : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) (IsWorldHash hs C))
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (p : Program P) (cs : ClearState P),
      AllQueriesSatisfy (p.clearFrom hash seeds second cs) (IsWorldHash hs C) := by
  have hF : ∀ (seeds : C.Term → Seed) x,
      AllQueriesSatisfy (Tsig.F hash seeds x) (IsWorldHash hs C) := fun seeds x =>
    allQueriesSatisfy_bind (allQueries_mapM _ (fun T => prf (seeds T) x) _)
      fun _ => allQueriesSatisfy_pure _ _
  have hclear : ∀ (cs : ClearState P) (i : Instr P),
      AllQueriesSatisfy (i.clear hash seeds second cs) (IsWorldHash hs C) := by
    intro cs i
    cases i with
    | input block select =>
      cases second with
      | none =>
        simp only [Instr.clear, pure_bind]
        exact allQueriesSatisfy_bind (allQueries_mapM _ (hF seeds) _) fun _ =>
          allQueriesSatisfy_pure _ _
      | some seeds' =>
        simp only [Instr.clear]
        exact allQueriesSatisfy_bind (allQueries_mapM _ (hF seeds) _) fun _ =>
          allQueriesSatisfy_bind (allQueries_mapM _ (hF seeds') _) fun _ =>
            allQueriesSatisfy_pure _ _
    | «public» step =>
      refine allQueriesSatisfy_bind ?_ fun _ => allQueriesSatisfy_pure _ _
      exact AllQueriesSatisfy.simulateQ (allQueriesSatisfy_of_forall (P := fun _ => True)
        (fun _ => trivial) _) fun t _ => lanes t
    | _ => exact allQueriesSatisfy_pure _ _
  intro p
  induction p with
  | nil => intro cs; exact allQueriesSatisfy_pure _ _
  | cons i p ih =>
    intro cs
    simp only [Program.clearFrom, List.foldlM_cons]
    refine allQueriesSatisfy_bind ?_ fun cs' => ih cs'
    unfold Instr.clearStep
    split_ifs
    · exact allQueriesSatisfy_pure _ _
    · refine allQueriesSatisfy_bind (hclear cs i) fun r => ?_
      cases r <;> exact allQueriesSatisfy_pure _ _

/-- The clear evaluation of a part of the program of a run calls only the hash oracles, when the
lanes and the PRF of the hash call only the hash oracles. -/
theorem Run.allQueries_clear
    {ι : Type} [DecidableEq ι] {hs : OracleSpec ι} [∀ t, SampleableType (hs.Range t)]
    {C : Committee} {P : Type} (real : Hash C (OracleComp (unifSpec + hs)))
    (hashOnly : HashOnly hs C real.toHash) (R : Run C P) (p : Program P) :
    AllQueriesSatisfy (R.clear real p) (IsWorldHash hs C) :=
  allQueries_clearFrom _ (fun input => allQueries_liftStreams (hashOnly.1 input))
    (fun seed x => allQueries_liftStreams (hashOnly.2 seed x)) _ _ p _

/-- The hash of the closed claims calls only the byte oracle in the lanes and in the PRF. -/
theorem romHash_hashOnly (aes : Aes) :
    HashOnly HashSpec C (romHash C aes).toHash := by
  refine ⟨fun input => ?_, fun seed x => ?_⟩
  · show AllQueriesSatisfy ((romHash C aes).lanes input) _
    rw [romHash_lanes_eq, map_eq_bind_pure_comp]
    exact (allQueriesSatisfy_query_bind_iff _ _ _).2 ⟨trivial, fun _ => allQueriesSatisfy_pure _ _⟩
  · show AllQueriesSatisfy ((romHash C aes).prf seed x) _
    rw [romHash_prf_eq]
    exact allQueries_map _ ((allQueriesSatisfy_query_iff _ _).2 trivial)

/-! ## The coins of the dealer -/

/-- Coins keep the world. -/
theorem run_liftComp_coins {β : Type} (x : ProbComp β) (w : World hs C) :
    (simulateQ worldImpl (liftComp x (unifSpec + StreamWorld hs C))).run w =
      (fun b => (b, w)) <$> x := by
  induction x using OracleComp.inductionOn generalizing w with
  | pure b => simp
  | query_bind t k ih =>
    rw [liftComp_bind, simulateQ_bind, StateT.run_bind]
    simp only [ih]
    have hq : (simulateQ worldImpl (liftComp (liftM (OracleSpec.query t) : ProbComp _)
        (unifSpec + StreamWorld hs C))).run w =
          (fun a => (a, w)) <$> (liftM (OracleSpec.query t) : ProbComp _) := rfl
    rw [hq, bind_map_left, map_bind]

/-! ## The corrupt operators in a phase -/

omit [DecidableEq ι] [∀ t, SampleableType (hs.Range t)] in
/-- A phase depends only on the programs of the honest operators. -/
theorem executePhase_congr_honest {κ κ' : Type} {spec : OracleSpec κ} {m : Type → Type}
    [Monad m] {G : OracleSpec κ'} {α : Type} (Ro : Roles spec m) (D : Coalition C)
    (A : NetAdversary spec C E) (fuel : ℕ) (state : A.State)
    (program program' : C.Party → PartyM spec C E G α)
    (h : ∀ i, i ∉ D.1 → program i = program' i) :
    executePhase Ro D A fuel state program = executePhase Ro D A fuel state program' := by
  have e : (fun i => if i ∈ D.1 then pure (Step.done none) else Ro.honest
      (advance (program i).run)) = (fun i => if i ∈ D.1 then pure (Step.done none) else
        Ro.honest (advance (program' i).run) : C.Party → m (Step spec C E G α)) := by
    funext i
    by_cases hi : i ∈ D.1
    · simp only [hi, ite_true]
    · simp only [hi, ite_false, h i hi]
  simp only [executePhase, startSteps, e]

/-! ## The accept probabilities -/

/-- A transport along equal bits in both directions of the complement bounds the distance of the
accept probabilities. -/
theorem abs_sub_le_of_transports {x y : ProbComp Bool} {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : Transports ε (· = ·) x y) :
    |(Pr{let b ← x}[b = true]).toReal - (Pr{let b ← y}[b = true]).toReal| ≤ ε.toReal := by
  have h1 := h (fun b => b = true) (fun b => b = true) fun a b hab ha => hab ▸ ha
  have h2 := h (fun b => ¬ b = true) (fun b => ¬ b = true) fun a b hab ha => hab ▸ ha
  have sx := prEvent_add_prEvent_not_eq_prEvent_true x fun b => b = true
  have sy := prEvent_add_prEvent_not_eq_prEvent_true y fun b => b = true
  rw [prEvent_true_eq_one] at sx sy
  have fx : Pr{let b ← x}[b = true] ≠ ⊤ := prEvent_ne_top _
  have fy : Pr{let b ← y}[b = true] ≠ ⊤ := prEvent_ne_top _
  have fx' : Pr{let b ← x}[¬ b = true] ≠ ⊤ := prEvent_ne_top _
  have fy' : Pr{let b ← y}[¬ b = true] ≠ ⊤ := prEvent_ne_top _
  have r1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fy, hε⟩) h1
  have r2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fy', hε⟩) h2
  rw [ENNReal.toReal_add fy hε] at r1
  rw [ENNReal.toReal_add fy' hε] at r2
  have tx := congrArg ENNReal.toReal sx
  have ty := congrArg ENNReal.toReal sy
  rw [ENNReal.toReal_add fx fx', ENNReal.toReal_one] at tx
  rw [ENNReal.toReal_add fy fy', ENNReal.toReal_one] at ty
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- The error of a program is finite. -/
theorem Program.emulationError_ne_top [Field E] [Fintype E] [Algebra Bit E] (p : Program P) :
    Program.emulationError E p ≠ ⊤ := by
  unfold Program.emulationError
  suffices h : ∀ (q : Program P) (s : Sym), Program.sumFrom (fun s i => i.emulationError E s) s q ≠ ⊤
    from h p Sym.start
  intro q
  induction q with
  | nil => intro s; simp [Program.sumFrom]
  | cons i q ih =>
    intro s
    have hi : i.emulationError E s ≠ ⊤ := by cases i <;> simp [Instr.emulationError]
    unfold Program.sumFrom
    cases hn : i.next s with
    | none => simpa using hi
    | some s' => exact ENNReal.add_ne_top.2 ⟨hi, ih s'⟩

end ThresholdLeanXmss.Mpc

module

public import ThresholdLeanXmssDkg.Proofs.Mpc.CeremonyGames.Complete
public import ThresholdLeanXmssDkg.Proofs.Mpc.Law

/-!
# The output of a clear evaluation does not read the second seeds

The registers and the abort flag of a clear evaluation do not depend on the second seeds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Mpc

open ThresholdLeanXmss.Dkg ThresholdLeanXmss.Dkg.TreeGeneration
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open OracleComp OracleSpec ENNReal

variable {C : Committee}

/-- A clear state with the parts of the second seeds removed. -/
private def ClearState.forget {P : Type} (s : ClearState P) : ClearState P :=
  { s with shadow := [], pending := (s.pending.1, []), openings := s.openings.map fun o => (o.1, []) }

section Forget

variable {ι : Type} {hs : OracleSpec ι} {P : Type}
  (h : (t : (unifSpec + hs).Domain) → (unifSpec + hs).Range t)
  (hash : Tsig.Hash C (OracleComp (unifSpec + hs))) (seeds : C.Term → Seed)

private theorem evalAt_bind {α β : Type} (oa : OracleComp (unifSpec + hs) α)
    (f : α → OracleComp (unifSpec + hs) β) : evalAt h (oa >>= f) = evalAt h (f (evalAt h oa)) := by
  simp [evalAt]

private theorem evalAt_map {α β : Type} (f : α → β) (oa : OracleComp (unifSpec + hs) α) :
    evalAt h (f <$> oa) = f (evalAt h oa) := by
  simp [evalAt]

/-- One instruction in the clear gives the same state, with no parts of the second seeds, on the
second seeds and on no second seeds. -/
private theorem Instr.clear_forget (second : Option (C.Term → Seed)) (s : ClearState P) (i : Instr P) :
    (evalAt h (i.clear hash seeds second s)).map ClearState.forget =
      (evalAt h (i.clear hash seeds none s.forget)).map ClearState.forget := by
  cases i <;> cases second <;> simp [Instr.clear, ClearState.forget, evalAt_bind, evalAt_map, evalAt_pure] <;>
    first
    | (split_ifs with hl <;> simp [hl])
    | (congr 1; funext pub; simp [ClearState.forget])

private theorem Instr.clearStep_forget (second : Option (C.Term → Seed)) (s : ClearState P) (i : Instr P) :
    (evalAt h (Instr.clearStep hash seeds second s i)).forget =
      (evalAt h (Instr.clearStep hash seeds none s.forget i)).forget := by
  have e := Instr.clear_forget h hash seeds second s i
  unfold Instr.clearStep
  by_cases hf : s.failed
  · simp [hf, ClearState.forget, evalAt_pure]
  · have hf' : s.forget.failed = false := by simpa [ClearState.forget] using hf
    simp only [hf, hf', Bool.false_eq_true, ↓reduceIte, evalAt_bind]
    revert e
    cases evalAt h (i.clear hash seeds second s) <;> cases evalAt h (i.clear hash seeds none s.forget) <;>
      simp [evalAt_pure, ClearState.forget]

/-- The clear evaluation gives the same state, with no parts of the second seeds, on the second
seeds and on no second seeds. -/
private theorem Program.clearFrom_forget (second : Option (C.Term → Seed)) (p : Program P) (s : ClearState P) :
    (evalAt h (p.clearFrom hash seeds second s)).forget =
      (evalAt h (p.clearFrom hash seeds none s.forget)).forget := by
  induction p generalizing s second with
  | nil => simp [Program.clearFrom, evalAt_pure, ClearState.forget]
  | cons i p ih =>
    simp only [Program.clearFrom, List.foldlM_cons, evalAt_bind] at ih ⊢
    rw [ih, ih none (evalAt h (Instr.clearStep hash seeds none s.forget i)),
      Instr.clearStep_forget]

end Forget

/-- The lift of the clear evaluation to the world with the streams is the clear evaluation with the
lifted hash. -/
theorem liftStreams_evaluate (aes : Aes) (F : MpcFamily C) (publicParam : PublicParam) (seeds : C.Term → Seed)
    (request : F.Request) :
    Dkg.liftStreams (C := C) (F.evaluate (romHash C aes).toHash publicParam seeds request) =
      F.evaluate (liftedHash aes) publicParam seeds request := by
  unfold MpcFamily.evaluate
  rw [map_eq_bind_pure_comp, liftStreams_isMonadHom.map_bind, liftStreams_clear]
  simp only [Function.comp_apply, liftStreams_isMonadHom.map_pure, map_eq_bind_pure_comp]
  rfl

/-- The clear evaluation calls only queries in `Q`, when the lanes and the PRF of the hash call
only queries in `Q`. -/
private theorem allQueries_clearFrom_of {ι : Type} {hs : OracleSpec ι} {P : Type}
    (Q : (unifSpec + hs).Domain → Prop) (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (lanes : ∀ input, AllQueriesSatisfy (hash.lanes input) Q)
    (prf : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) Q)
    (seeds : C.Term → Seed) (second : Option (C.Term → Seed)) :
    ∀ (p : Program P) (cs : ClearState P), AllQueriesSatisfy (p.clearFrom hash seeds second cs) Q := by
  have hF : ∀ (seeds : C.Term → Seed) x, AllQueriesSatisfy (Tsig.F hash seeds x) Q := fun seeds x =>
    allQueriesSatisfy_bind (allQueries_mapM _ (fun T => prf (seeds T) x) _)
      fun _ => allQueriesSatisfy_pure _ _
  have hclear : ∀ (cs : ClearState P) (i : Instr P), AllQueriesSatisfy (i.clear hash seeds second cs) Q := by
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

/-- The clear evaluation of a family calls only queries in `Q`, when the lanes and the PRF of the
hash call only queries in `Q`. -/
theorem MpcFamily.evaluate_allQueries (F : MpcFamily C) {ι : Type} {hs : OracleSpec ι}
    (Q : (unifSpec + hs).Domain → Prop) (hash : Tsig.Hash C (OracleComp (unifSpec + hs)))
    (lanes : ∀ input, AllQueriesSatisfy (hash.lanes input) Q)
    (prf : ∀ seed x, AllQueriesSatisfy (hash.prf seed x) Q)
    (publicParam : PublicParam) (seeds : C.Term → Seed) (request : F.Request) :
    AllQueriesSatisfy (F.evaluate hash publicParam seeds request) Q :=
  allQueriesSatisfy_map' _ (allQueries_clearFrom_of Q hash lanes prf seeds none _ _)

/-- With the clear evaluation and its output both settled in one world, the clear evaluation has
not failed and its output is the settled output. -/
theorem clear_output_eq_of_reads (F : MpcFamily C) (sep : F.Separated)
    (hashT : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hashT.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hashT.prf seed x) (IsWorldHash HashSpec C))
    (publicParam : PublicParam) (seeds : C.Term → Seed) (request : F.Request)
    {w : World HashSpec C} {cs : ClearState F.Pub} {t : F.Out}
    (hcs : Settled w (Program.clear hashT seeds (F.program publicParam request) F.start) cs)
    (ht : Settled w (F.evaluate hashT publicParam seeds request) t) :
    cs.failed = false ∧ F.output cs.pub = t := by
  have qC : AllQueriesSatisfy (Program.clear hashT seeds (F.program publicParam request) F.start)
      (IsWorldHash HashSpec C) := allQueries_clearFrom hashT lanesQ prfQ seeds none _ _
  have qT : AllQueriesSatisfy (F.evaluate hashT publicParam seeds request) (IsWorldHash HashSpec C) :=
    allQueriesSatisfy_map' _ qC
  have eC := Settled.evalAt qC _ worldAnswers_hash hcs
  have eT := Settled.evalAt qT _ worldAnswers_hash ht
  have mem : cs ∈ support ((F.program publicParam request).clearFrom
      (mapHash (fun {_} oa => simulateQ (fixImpl (worldAnswers w)) oa) hashT) seeds none
      (ClearState.start F.start)) := by
    rw [← simulateQ_clearFrom, simulateQ_fixImpl]
    exact (mem_support_pure_iff _ _).2 eC.symm
  refine ⟨sep.not_failed _ seeds none publicParam request _ rfl cs mem, ?_⟩
  rw [← eT]
  unfold MpcFamily.evaluate
  rw [evalAt_map, ← eC]

/-- **The output of a settled clear evaluation.** After the read of the clear evaluation on the
seeds `seeds` and the second seeds `second`, and a later read of the clear evaluation on `seeds`,
the first has not failed and the outputs agree. -/
theorem output_eq_of_reads (F : MpcFamily C) (sep : F.Separated)
    (hashT : Tsig.Hash C (OracleComp (unifSpec + StreamWorld HashSpec C)))
    (lanesQ : ∀ x, AllQueriesSatisfy (hashT.lanes x) (IsWorldHash HashSpec C))
    (prfQ : ∀ seed x, AllQueriesSatisfy (hashT.prf seed x) (IsWorldHash HashSpec C))
    (publicParam : PublicParam) (seeds : C.Term → Seed)
    (second : Option (C.Term → Seed)) (request : F.Request)
    {w : World HashSpec C} {full : ClearState F.Pub}
    (hfull : Settled w ((F.program publicParam request).clearFrom hashT seeds second
      (ClearState.start F.start)) full)
    {w' : World HashSpec C} (hle : w ≤ w') {p : F.Out × World HashSpec C}
    (hp : p ∈ support ((simulateQ worldImpl (F.evaluate hashT publicParam seeds request)).run w')) :
    full.failed = false ∧ F.output full.pub = p.1 := by
  have qN : AllQueriesSatisfy ((F.program publicParam request).clearFrom hashT seeds none
      (ClearState.start F.start)) (IsWorldHash HashSpec C) := allQueries_clearFrom hashT lanesQ prfQ seeds none _ _
  have qT : AllQueriesSatisfy (F.evaluate hashT publicParam seeds request) (IsWorldHash HashSpec C) :=
    allQueriesSatisfy_map' _ qN
  have qC : AllQueriesSatisfy ((F.program publicParam request).clearFrom hashT seeds second
      (ClearState.start F.start)) (IsWorldHash HashSpec C) := allQueries_clearFrom hashT lanesQ prfQ seeds second _ _
  have l := run_support_le _ _ _ hp
  have sT := (replays_of_allQueries qT w' p hp).2
  have sC := hfull.mono (hle.trans l)
  have hc : ∀ x v, p.2.1 x = some v → worldAnswers p.2 (.inr (.inl x)) = v := worldAnswers_hash
  have eT := Settled.evalAt qT _ hc sT
  have eC := Settled.evalAt qC _ hc sC
  set h := worldAnswers p.2
  have start : (ClearState.start F.start).forget = ClearState.start F.start := rfl
  have same := Program.clearFrom_forget h hashT seeds second (F.program publicParam request)
    (ClearState.start F.start)
  rw [eC, start] at same
  have mem : full ∈ support ((F.program publicParam request).clearFrom
      (mapHash (fun {_} oa => simulateQ (fixImpl h) oa) hashT) seeds second (ClearState.start F.start)) := by
    rw [← simulateQ_clearFrom, simulateQ_fixImpl, eC]
    exact (mem_support_pure_iff _ _).2 rfl
  refine ⟨sep.not_failed _ seeds second publicParam request _ rfl full mem, ?_⟩
  rw [← eT]
  unfold MpcFamily.evaluate Program.clear
  rw [evalAt_map]
  exact congrArg (fun s => F.output s.pub) same

end ThresholdLeanXmss.Mpc

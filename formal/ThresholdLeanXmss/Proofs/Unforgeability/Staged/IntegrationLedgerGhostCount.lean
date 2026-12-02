module

public import ThresholdLeanXmss.Proofs.Unforgeability.Staged.IntegrationLedgerGhostStep

/-!
# Proofs: the guarded selection count

The steps of the potentials on the ghost run give the bounds of `Scan/PerKey.lean` on the ghost
run. A guarded cached selection of a win is a pre-signing partner or a post-signing repeat of the
guarded ledger. So it costs the own encoding calls and the encoding calls of the check, over
`2^128`.
-/

@[expose] public section

open OracleComp OracleSpec ENNReal

namespace LeanXmssStaged.CappedChain

open XmssSecurity (CappedEncodingMonitor.IsEncodingHashQuery
    Concrete.CacheView.digestAt_eq_of_cache_eq_some Concrete.CacheView.encodingHash
    Concrete.CacheView.encodingInput Concrete.CacheView.encodingInput_injective Ghost.Inv
    HashOutput HashSpec OracleWorld SigningCacheEntry TargetSum.decodeDigest
    const_mul_probEvent_le_expectedFinal digestBits encodingInputLeafIndex?_encodingInput
    expectedFinal expectedFinal_ge expectedFinal_le expectedSimulatedCost
    expectedSimulatedCost_add expectedSimulatedCost_const_mul expectedSimulatedCost_mono
    expectedSimulatedCost_query_bind expectedSimulatedQueryCount romImpl)
open XmssSecurity.CappedChain

open EthLib.Cryptography
open LeanXmssStaged
open EthLib.Cryptography.Xmss.Unforgeability
open XmssSecurity.Ghost XmssSecurity.Partner

local notation "N" => ((2 ^ digestBits : ℕ) : ℝ≥0∞)

/-! ## The ghost run without its ghost parts -/

/-- Without its trace and its count, the ghost run is the count run. -/
theorem ghostRun_count (v : View) {α : Type} (oa : OracleComp AdversarySpec α) (s : GhostState) :
    (fun r => (r.1, r.2.1)) <$> (simulateQ (ghostImpl v) oa).run s =
      (simulateQ (countImpl v) oa).run s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      simp only [ghostImpl, StateT.run_mk, bind_map_left]
      exact bind_congr fun x => ih x.1 _

/-- A cost of each call that reads only the call has the same expectation on the ghost run and on
the count run. -/
theorem ghostCost_eq (v : View) (cost : AdversarySpec.Domain → ℝ≥0∞) {α : Type}
    (oa : OracleComp AdversarySpec α) (s : GhostState) :
    expectedSimulatedCost (ghostImpl v) (fun t _ => cost t) oa s =
      expectedSimulatedCost (countImpl v) (fun t _ => cost t) oa s.1 := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
      rw [expectedSimulatedCost_query_bind, expectedSimulatedCost_query_bind]
      congr 1
      simp only [ghostImpl, StateT.run_mk, OracleComp.tsum_prEvent_map_mul, ih]

/-- The count of own hash calls after a call. -/
theorem gtick_eq (t : AdversarySpec.Domain) (k : ℕ) :
    gtick t k = if SufCma.IsAdversaryHash HashSpec RequestA AnswerA t then k + 1 else k := by
  rcases t with (n | x) | q <;> simp [gtick, SignatureAlg.IsHashQuery]

/-- The budget of own hash calls is never exceeded on the ghost run. -/
theorem ghost_overBudget_eq_zero (z : Input × View) (Q : ℕ) {α : Type}
    (oa : OracleComp AdversarySpec α) :
    ∀ (n : ℕ) (s : GhostState),
      IsQueryBoundP oa (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) n → s.2.2 + n ≤ Q →
      expectedSimulatedCost (ghostImpl z.2) (liftCost z (overBudget Q)) oa s = 0 := by
  induction oa using OracleComp.inductionOn with
  | pure x => intros; simp
  | query_bind t f ih =>
      intro n s hbound hk
      rw [isQueryBoundP_query_bind_iff] at hbound
      rw [expectedSimulatedCost_query_bind]
      have hcost : liftCost z (overBudget Q) t s = 0 := by
        rcases t with (m | x) | q
        · show overBudget Q _ (proj z s) = 0
          simp [overBudget, IsAdvHash]
        · have hpos := hbound.1.resolve_left (by simp [SignatureAlg.IsHashQuery])
          show overBudget Q _ (proj z s) = 0
          unfold overBudget
          rw [ite_eq_right]
          rintro ⟨-, hQ⟩
          change Q ≤ s.2.2 at hQ
          omega
        · rfl
      rw [hcost, zero_add]
      refine tsum_eq_zero_iff.2 fun r => ?_
      by_cases hr : r ∈ support ((ghostImpl z.2 t).run s)
      · simp only [ghostImpl, StateT.run_mk, support_map, Set.mem_image] at hr
        obtain ⟨x, -, rfl⟩ := hr
        refine mul_eq_zero_of_right _ (ih x.1 _ _ (hbound.2 x.1) ?_)
        simp only [gtick_eq]
        split_ifs with h
        · have := hbound.1.resolve_left (not_not.2 h)
          omega
        · exact hk
      · rw [prEvent_eq_zero_of_not_mem_support _ hr, zero_mul]

/-! ## The two potentials on the ghost run -/

section PerStart

variable {j : StartLaw} (hj : Starts j) {z : Input × View} (hz : z ∈ support j)
  (hc0 : ∀ e y, z.1.2 (input z.2.secretKey.parameter e y) = none)
include hj hz hc0

omit hc0 in
/-- The invariant of the ghost run and the invariant of the model. -/
theorem ghostInv_both_step (t : AdversarySpec.Domain) (s : GhostState)
    (hs : GhostInv z s ∧ Ghost.Inv z.2.secretKey (proj z s))
    (r : AdversarySpec.Range t × GhostState) (hr : r ∈ support ((ghostImpl z.2 t).run s)) :
    GhostInv z r.2 ∧ Ghost.Inv z.2.secretKey (proj z r.2) :=
  ⟨ghostInv_step hj hz t s hs.1 r hr, inv_ghost hj hz t s hs.1 hs.2 r hr⟩

theorem ghostInv_both_start :
    GhostInv z (ghostStart z) ∧ Ghost.Inv z.2.secretKey (proj z (ghostStart z)) :=
  ⟨ghostInv_start hj hz, inv_initial z.2.secretKey hc0⟩

/-- The bound of the bad event before the binding holds on the ghost run.

It is `preBad_le_of_overBudget` of `Scan/PerKey.lean`, with the steps of
`Proofs/Unforgeability/Staged/IntegrationLedgerGhostStep.lean`. -/
theorem ghost_preBad_le (Q : ℕ) (hQ : Q ≤ 2 ^ 127) {α : Type} (oa : OracleComp AdversarySpec α)
    (hover : expectedSimulatedCost (ghostImpl z.2) (liftCost z (overBudget Q)) oa
      (ghostStart z) = 0) :
    N * N * Pr{let r ← (simulateQ (ghostImpl z.2) oa).run (ghostStart z)}[
        PreBad z.2.secretKey (proj z r.2).1.2] ≤
      ENNReal.ofReal (momentA pReal Q) *
        expectedSimulatedCost (ghostImpl z.2) (liftCost z (openCost z.2.secretKey)) oa
          (ghostStart z) := by
  classical
  set s0 := ghostStart z
  set I := ghostImpl z.2
  set sk := z.2.secretKey
  set cost := expectedSimulatedCost I (liftCost z (cost1 sk)) oa s0
  have hstep := ghostInv_both_step hj hz
  have hs0 := ghostInv_both_start hj hz hc0
  have hpre : N * N * Pr{let r ← (simulateQ I oa).run s0}[PreBad sk (proj z r.2).1.2] ≤ cost := by
    refine (const_mul_probEvent_le_expectedFinal I (fun s => f1 sk (proj z s))
      (fun s => PreBad sk (proj z s).1.2) (N * N) (fun s h => ?_) oa s0).trans ?_
    · unfold f1; rw [ite_eq_left h, mul_one]; exact le_self_add
    · refine (expectedFinal_le I hstep (fun s => f1 sk (proj z s)) (liftCost z (cost1 sk))
        (fun input s hs => f1_ghost hj hz input s hs.1) oa s0 hs0).trans (le_of_eq ?_)
      rw [show f1 sk (proj z s0) = 0 from f1_initial sk hc0, zero_add]
  have h2 : landing * cost ≤ expectedFinal I (fun s => f2 sk (proj z s)) oa s0 := by
    have h := expectedFinal_ge I hstep (fun s => f2 sk (proj z s))
      (fun input s => landing * liftCost z (cost1 sk) input s)
      (fun input s hs => f2_ghost hj hz input s hs.1) oa s0 hs0
    rwa [show f2 sk (proj z s0) = 0 from f2_initial sk hc0, zero_add,
      expectedSimulatedCost_const_mul] at h
  have h23 : landing * expectedFinal I (fun s => f2 sk (proj z s)) oa s0 ≤
      landing ^ 2 * expectedFinal I (fun s => f3 sk Q (proj z s)) oa s0 := by
    unfold expectedFinal
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    rw [mul_left_comm, mul_left_comm (landing ^ 2)]
    exact mul_le_mul' le_rfl (landing_mul_hvSum_le Q (k := (proj z r.2).2) sk.parameter
      (proj z r.2).1.1 (proj z r.2).1.2)
  have h3 : expectedFinal I (fun s => f3 sk Q (proj z s)) oa s0 ≤
      ENNReal.ofReal (momentA pReal Q) *
        expectedSimulatedCost I (liftCost z (openCost sk)) oa s0 := by
    refine (expectedFinal_le I hstep (fun s => f3 sk Q (proj z s)) (liftCost z (cost3 sk Q))
      (fun input s hs => f3_ghost hj hz Q hQ input s hs.1 hs.2) oa s0 hs0).trans (le_of_eq ?_)
    have hcost : liftCost z (cost3 sk Q) = fun t s => liftCost z (overBudget Q) t s +
        ENNReal.ofReal (momentA pReal Q) * liftCost z (openCost sk) t s := by
      funext t s
      rcases t with w | q
      · rfl
      · simp [liftCost]
    rw [show f3 sk Q (proj z s0) = 0 from f3_initial sk hc0 Q, zero_add, hcost,
      expectedSimulatedCost_add, expectedSimulatedCost_const_mul, hover, zero_add]
  have hl0 : landing ^ 2 ≠ 0 := pow_ne_zero 2 landing_ne_zero
  have hlt : landing ^ 2 ≠ ⊤ := pow_ne_top landing_ne_top
  have hcost : cost ≤ ENNReal.ofReal (momentA pReal Q) *
      expectedSimulatedCost I (liftCost z (openCost sk)) oa s0 := by
    rw [← ENNReal.mul_le_mul_iff_right hl0 hlt]
    calc landing ^ 2 * cost = landing * (landing * cost) := by ring
      _ ≤ landing * expectedFinal I (fun s => f2 sk (proj z s)) oa s0 := mul_le_mul' le_rfl h2
      _ ≤ _ := h23.trans (mul_le_mul' le_rfl h3)
  exact hpre.trans hcost

/-- The collision bound of one start holds on the ghost run. It is `collision_le_of_charged` of
`Scan/PerKey.lean`. The guarded ledger has at most one binding entry per leaf index. A first entry
is partnered before its binding or repeated later. -/
theorem ghost_collision_le (Q : ℕ) (hQ : Q < 2 ^ 127) {α β : Type}
    (oa : OracleComp AdversarySpec α) (cont : α × GhostState → OracleComp OracleWorld β)
    (hover : expectedSimulatedCost (ghostImpl z.2) (liftCost z (overBudget Q)) oa
      (ghostStart z) = 0) :
    N * N * Pr{let y ← ((simulateQ (ghostImpl z.2) oa).run (ghostStart z) >>= fun r =>
        (fun w => (r, w)) <$> (simulateQ romImpl (cont r)).run r.2.1.2)}[
        (proj z y.1.2).1.2.leafIndices.Nodup ∧
        (PreBad z.2.secretKey (proj z y.1.2).1.2 ∨
          PostBad z.2.secretKey.parameter (proj z y.1.2).1.2 y.2.2)] ≤
      N * (expectedSimulatedCost (ghostImpl z.2) (liftCost z (openCost z.2.secretKey)) oa
          (ghostStart z) +
        expectedSimulatedCost (ghostImpl z.2) (liftCost z (signedCost z.2.secretKey)) oa
          (ghostStart z) +
        ∑' r, Pr{let x ← (simulateQ (ghostImpl z.2) oa).run (ghostStart z)}[x = r] *
          expectedSimulatedQueryCount romImpl
            (CappedEncodingMonitor.IsEncodingHashQuery z.2.secretKey.parameter) (cont r)
            r.2.1.2) := by
  classical
  set s0 := ghostStart z
  set I := ghostImpl z.2
  set sk := z.2.secretKey
  set P := sk.parameter
  set run := (simulateQ I oa).run s0
  set Ecount := fun r : α × GhostState =>
    expectedSimulatedQueryCount romImpl (CappedEncodingMonitor.IsEncodingHashQuery P) (cont r)
      r.2.1.2
  set Cont := fun r : α × GhostState => (simulateQ romImpl (cont r)).run r.2.1.2
  set Ind := fun r : α × GhostState =>
    if PreBad sk (proj z r.2).1.2 then (1 : ℝ≥0∞) else 0
  have hsplit : N * N * Pr{let y ← run >>= fun r => (fun w => (r, w)) <$> Cont r}[
        (proj z y.1.2).1.2.leafIndices.Nodup ∧
          (PreBad sk (proj z y.1.2).1.2 ∨ PostBad P (proj z y.1.2).1.2 y.2.2)] ≤
      ∑' r, Pr{let x ← run}[x = r] *
        (N * N * Ind r + (f4 sk (proj z r.2) + N * Ecount r)) := by
    rw [OracleComp.prEvent_bind_eq_tsum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun r => ?_
    rw [mul_left_comm]
    refine mul_le_mul' le_rfl ?_
    rw [prEvent_map, OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
    calc ∑' w, N * N * (if (fun y : (α × GhostState) × (β × QueryCache HashSpec) =>
        (proj z y.1.2).1.2.leafIndices.Nodup ∧
          (PreBad sk (proj z y.1.2).1.2 ∨ PostBad P (proj z y.1.2).1.2 y.2.2))
            ((fun w => (r, w)) w) then Pr{let x ← Cont r}[x = w] else 0) ≤
          ∑' w, Pr{let x ← Cont r}[x = w] *
            (N * N * Ind r + N * N * postPot P (proj z r.2).1.2 w.2) := by
          refine tsum_le_tsum fun w => ?_
          dsimp only
          by_cases h1 : (proj z r.2).1.2.leafIndices.Nodup ∧
              (PreBad sk (proj z r.2).1.2 ∨ PostBad P (proj z r.2).1.2 w.2)
          · rw [ite_eq_left h1, mul_comm]
            refine mul_le_mul' le_rfl ?_
            by_cases h2 : PreBad sk (proj z r.2).1.2
            · rw [show Ind r = 1 from ite_eq_left h2, mul_one]; exact le_self_add
            · rw [show Ind r = 0 from ite_eq_right h2, mul_zero, zero_add]
              unfold postPot
              rw [ite_eq_left ⟨h1.1, h1.2.resolve_left h2⟩, mul_one]
          · rw [ite_eq_right h1, mul_zero]; exact zero_le
      _ = (∑' w, Pr{let x ← Cont r}[x = w]) * (N * N * Ind r) +
            ∑' w, Pr{let x ← Cont r}[x = w] * (N * N * postPot P (proj z r.2).1.2 w.2) := by
          simp_rw [mul_add]
          rw [tsum_add, ENNReal.tsum_mul_right]
      _ ≤ 1 * (N * N * Ind r) + (N * N * postPot P (proj z r.2).1.2 r.2.1.2 + N * Ecount r) :=
          add_le_add (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl)
            (postPot_final_le sk (proj z r.2).1.2 (cont r) r.2.1.2)
      _ = _ := by rw [one_mul]; rfl
  have hpre := ghost_preBad_le hj hz hc0 Q hQ.le oa hover
  have hf4 : expectedFinal I (fun s => f4 sk (proj z s)) oa s0 ≤
      N * expectedSimulatedCost I (liftCost z (signedCost sk)) oa s0 := by
    refine (expectedFinal_le I (ghostInv_both_step hj hz) (fun s => f4 sk (proj z s))
      (liftCost z (cost4 sk)) (fun input s hs => f4_ghost hj hz input s hs.1) oa s0
      (ghostInv_both_start hj hz hc0)).trans (le_of_eq ?_)
    have hcost : liftCost z (cost4 sk) = fun t s => N * liftCost z (signedCost sk) t s := by
      funext t s
      rcases t with w | q
      · rfl
      · simp [liftCost]
    rw [show f4 sk (proj z s0) = 0 from
        show N * N * postPot P [] z.1.2 = 0 by rw [postPot_nil, mul_zero],
      zero_add, hcost, expectedSimulatedCost_const_mul]
  refine hsplit.trans ?_
  calc ∑' r, Pr{let x ← run}[x = r] * (N * N * Ind r + (f4 sk (proj z r.2) + N * Ecount r)) =
      N * N * Pr{let r ← run}[PreBad sk (proj z r.2).1.2] +
        expectedFinal I (fun s => f4 sk (proj z s)) oa s0 +
        N * ∑' r, Pr{let x ← run}[x = r] * Ecount r := by
        simp_rw [mul_add]
        rw [tsum_add, tsum_add, add_assoc, expectedFinal, ← ENNReal.tsum_mul_left,
          OracleComp.prEvent_eq_tsum_ite, ← ENNReal.tsum_mul_left]
        congr 1
        · refine tsum_congr fun r => ?_
          simp only [Ind]
          split_ifs <;> ring
        · congr 1
          exact tsum_congr fun r => mul_left_comm _ _ _
    _ ≤ N * expectedSimulatedCost I (liftCost z (openCost sk)) oa s0 +
          N * expectedSimulatedCost I (liftCost z (signedCost sk)) oa s0 +
          N * ∑' r, Pr{let x ← run}[x = r] * Ecount r :=
        add_le_add (add_le_add (hpre.trans (mul_le_mul' (momentA_le_N hQ) le_rfl)) hf4) le_rfl
    _ = _ := by rw [← mul_add, ← mul_add]

end PerStart

/-! ## The guarded selection count -/

/-- The ghost run of a start, then the check of its forgery. -/
noncomputable def ghostCheckRun (z : Input × View) (a : AdvD) :
    ProbComp ((SufCma.Forgery Xmss.Message AnswerA × GhostState) × (Bool × QueryCache HashSpec)) :=
  (simulateQ (ghostImpl z.2) (a.main z.1.1.1)).run (ghostStart z) >>= fun r =>
    (fun w => (r, w)) <$> (simulateQ romImpl
      (SufCma.checkForgery schemeEager z.1.1.1 (r.1, r.2.1.1.2.1))).run r.2.1.2

/-- The bad event of the guarded ledger. The guarded ledger has at most one binding entry per
leaf index, and a first entry is partnered before its binding or repeated later. -/
def GuardedBad (x : Instrumented) : Prop :=
  (guarded x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2 x.2.1).leafIndices.Nodup ∧
    (PreBad x.1.2.secretKey (guarded x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2 x.2.1) ∨
      PostBad x.1.2.secretKey.parameter (guarded x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2 x.2.1)
        x.1.1.2)

/-- A guarded cached selection is the bad event of the guarded ledger, on each instrumented
run. It is `cachedSelection_event_le` at the entry that passed its guard. -/
theorem guardedBad_of_guardedSelection {j : StartLaw} (hj : Starts j) (a : AdvD)
    {x : Instrumented} (hx : x ∈ support (instrumentedRun j a)) (h : GuardedSelection x) :
    GuardedBad x := by
  classical
  have hmem : (x.1, x.2.1) ∈
      support (ledgerPreparedRun j a.main (SufCma.checkForgery schemeEager)) := by
    rw [← instrumentedRun_ledger, support_map]
    exact ⟨x, hx, rfl⟩
  have hf := ledgerSelectionFacts j hj a _ hmem
  have hprefix := ledgerPrefix_ledgerPreparedRun hj a.main _ _ hmem
  obtain ⟨t, ht, hcsc, hguard⟩ := h
  set G := guarded x.1.1.1.1.2.key x.1.1.1.1.1 x.2.2 x.2.1
  have htG : t ∈ G := List.mem_map.2 ⟨t, ht, ite_eq_left hguard⟩
  have hnodup : G.leafIndices.Nodup := by
    rw [guarded_leafIndices]
    exact hprefix.1
  have hfirst := first_of_nodup hnodup htG
  have hle := hprefix.2.1 t ht
  set sk := x.1.2.secretKey
  obtain ⟨signature, so, z, oo, hs, hso, hoo, hz, htr⟩ := hcsc
  refine ⟨hnodup, ?_⟩
  cases hz0 : t.initialCache
      (Concrete.CacheView.encodingInput sk.parameter t.request.leafIndex z) with
  | some o =>
      have hoo' : oo = o := Option.some.inj (hoo.symm.trans (hle.1 hz0))
      subst hoo'
      exact Or.inl ⟨t.request.leafIndex, t, hfirst, signature, so, z, oo, hs, hso, hz0, hz, htr⟩
  | none =>
      refine Or.inr ⟨t.request.leafIndex, t, hfirst, signature, so, z, oo, hs, hso, ?_, hoo, htr⟩
      cases hlocal : t.finalCache
          (Concrete.CacheView.encodingInput sk.parameter t.request.leafIndex z) with
      | none => exact hlocal
      | some o3 =>
          have houtput : o3 = oo := Option.some.inj ((hle.2 hlocal).symm.trans hoo)
          obtain ⟨encoding, hdecode⟩ := hf.selectedValid t ht signature hs so hso
          have hdecodeLocal : TargetSum.decodeDigest
              (Concrete.CacheView.encodingHash t.finalCache sk.parameter
                t.request.leafIndex z) = some encoding := by
            rw [Concrete.CacheView.encodingHash,
              Concrete.CacheView.digestAt_eq_of_cache_eq_some hlocal, houtput, ← htr]
            exact hdecode
          have hne : Concrete.CacheView.encodingInput sk.parameter t.request.leafIndex
              (t.request.message, signature.randomness) ≠
              Concrete.CacheView.encodingInput sk.parameter t.request.leafIndex z := fun h =>
            hz (Concrete.CacheView.encodingInput_injective _ _ h).symm
          have hnone := hf.preserves t ht signature hs t.request.leafIndex z encoding
            hdecodeLocal hne hz0
          rw [hlocal] at hnone
          cases hnone

/-- The instrumented result of a result of the ghost run and its check. -/
def ofGhost (z : Input × View)
    (y : (SufCma.Forgery Xmss.Message AnswerA × GhostState) × (Bool × QueryCache HashSpec)) :
    Instrumented :=
  ((((z.1.1, (y.1.1, y.1.2.1.1.2.1), y.2.1), y.2.2), z.2), y.1.2.1.1.2.2, y.1.2.2.1)

/-- The instrumented run is the ghost run with its check, for each start of the law. -/
theorem prEvent_instrumentedRun (j : StartLaw) (a : AdvD) (E : Instrumented → Prop) :
    Pr{let x ← instrumentedRun j a}[E x] =
      ∑' z, Pr{let w ← j}[w = z] * Pr{let y ← ghostCheckRun z a}[E (ofGhost z y)] := by
  rw [instrumentedRun, prEvent_map, ledgerPreparedRun, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => congrArg _ ?_
  rcases z with ⟨x, v⟩
  have h := ghostRun_eq v (a.main x.1.1) (x.1.2, [], []) x.2 [] 0
  simp only [List.nil_append, Prod.mk.eta, id_map'] at h
  simp only
  rw [withTrace, h, bind_map_left, ghostCheckRun, prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun r => congrArg _ ?_
  rw [prEvent_map, bind_pure_comp, prEvent_map]
  rfl

/-- The guarded selection count holds at one start. -/
theorem guardedBad_start_le {j : StartLaw} (hj : Starts j) (hfree : EncodingFreeStart j)
    {z : Input × View} (hz : z ∈ support j) (q : ℕ) (a : AdvD)
    (hadv : ∀ pk, IsQueryBoundP (a.main pk) (SufCma.IsAdversaryHash HashSpec RequestA AnswerA) q)
    (hq : q < 2 ^ 127) :
    Pr{let y ← ghostCheckRun z a}[GuardedBad (ofGhost z y)] ≤
      (ownCount (encodingClass z) z a + checkCount (encodingClass z) z a) / N := by
  have hc0 : ∀ e y, z.1.2 (input z.2.secretKey.parameter e y) = none := fun e y =>
    hfree z hz _ e (encodingInputLeafIndex?_encodingInput _ e y)
  have hover := ghost_overBudget_eq_zero z q (a.main z.1.1.1) q (ghostStart z) (hadv _)
    (by simp [ghostStart])
  have hcol := ghost_collision_le hj hz hc0 q hq (a.main z.1.1.1)
    (fun r => SufCma.checkForgery schemeEager z.1.1.1 (r.1, r.2.1.1.2.1)) hover
  have hX : expectedSimulatedCost (ghostImpl z.2) (liftCost z (openCost z.2.secretKey))
        (a.main z.1.1.1) (ghostStart z) +
      expectedSimulatedCost (ghostImpl z.2) (liftCost z (signedCost z.2.secretKey))
        (a.main z.1.1.1) (ghostStart z) ≤ ownCount (encodingClass z) z a := by
    rw [← expectedSimulatedCost_add]
    refine (expectedSimulatedCost_mono _ (fun t s => ?_) _ _).trans
      (le_of_eq (ghostCost_eq z.2 (fun t => if IsOwnQuery (encodingClass z) t then 1 else 0)
        (a.main z.1.1.1) (ghostStart z)))
    rcases t with w | q'
    · exact openCost_add_signedCost_le z.2.secretKey (.inl w) (proj z s)
    · simp [liftCost]
  set run := (simulateQ (ghostImpl z.2) (a.main z.1.1.1)).run (ghostStart z) with hrun
  have hsum : ∑' r, Pr{let x ← run}[x = r] *
        expectedSimulatedQueryCount romImpl
          (CappedEncodingMonitor.IsEncodingHashQuery z.2.secretKey.parameter)
          (SufCma.checkForgery schemeEager z.1.1.1 (r.1, r.2.1.1.2.1)) r.2.1.2 =
      checkCount (encodingClass z) z a := by
    have h := ghostRun_count z.2 (a.main z.1.1.1) (ghostStart z)
    simp only [ghostStart] at h
    rw [checkCount, countRun, ← h, OracleComp.tsum_prEvent_map_mul, hrun]
    rfl
  have hle : N * (N * Pr{let y ← ghostCheckRun z a}[GuardedBad (ofGhost z y)]) ≤
      N * (ownCount (encodingClass z) z a + checkCount (encodingClass z) z a) := by
    rw [← mul_assoc]
    refine hcol.trans (mul_le_mul' le_rfl ?_)
    rw [hsum]
    exact add_le_add hX le_rfl
  rw [ENNReal.mul_le_mul_iff_right N_ne_zero N_ne_top] at hle
  rw [ENNReal.le_div_iff_mul_le (Or.inl N_ne_zero) (Or.inl N_ne_top), mul_comm]
  exact hle

/-- The charge of the guarded cached selection holds. -/
theorem guardedSelectionCount (j : StartLaw) : GuardedSelectionCount j := by
  intro hj hfree q a hadv hq
  calc _ ≤ Pr{let x ← instrumentedRun j a}[GuardedBad x] :=
        prEvent_mono_of_support _ _ _ fun x hx h => guardedBad_of_guardedSelection hj a hx h.2
    _ = ∑' z, Pr{let w ← j}[w = z] * Pr{let y ← ghostCheckRun z a}[GuardedBad (ofGhost z y)] :=
        prEvent_instrumentedRun j a _
    _ ≤ ∑' z, Pr{let w ← j}[w = z] *
          ((ownCount (encodingClass z) z a + checkCount (encodingClass z) z a) / N) :=
        tsum_le_tsum fun z => by
          by_cases hz : z ∈ support j
          · exact mul_le_mul' le_rfl (guardedBad_start_le hj hfree hz q a hadv hq)
          · simp [prEvent_eq_zero_of_not_mem_support _ hz]
    _ = _ := by
        rw [expectedCharge, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        simp only [div_eq_mul_inv, mul_assoc]

end LeanXmssStaged.CappedChain

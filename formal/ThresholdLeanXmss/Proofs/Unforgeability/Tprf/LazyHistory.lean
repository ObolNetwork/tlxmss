module

public import ThresholdLeanXmss.Proofs.Unforgeability.Tprf.LazyStep

/-!
# The reachable history of the lazy world

`LazyState.History` is the invariant of the lazy world at each query boundary (`HistoryStep`).

- An exposing share completes `x` before the share. The free term of the log before the query has no
  value, so the completion finds a term with no value.
- An exposing corruption sweeps `points` before the keys. Each newly exposed point has a share, so it
  is in `points`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ThresholdLeanXmss.Tprf

open OracleComp OracleSpec
open EthLib.Cryptography EthLib.Cryptography.Xmss
open EthLib.Cryptography.HashSig (HashSpec HashInput HashOutput)
open EthLib.Base (listEquivByteArray)
open Tsig (Point)

variable {C : Committee}

/-- The changes of a share of operator `i` at `x`. It writes only term slots of `x` that `i` is not
in. -/
def ShareRel (x : Point) (i : C.Party) (st st' : LazyState C) : Prop :=
  st'.master = st.master ∧ st'.f = st.f ∧ st'.points = st.points ∧ st'.completed = st.completed ∧
    (∀ k v, st.cache k = some v → st'.cache k = some v) ∧ (∀ k, st'.cache k ≠ st.cache k → k.2 = x ∧ i ∉ k.1.1)

theorem shareRel_refl (x : Point) (i : C.Party) (st : LazyState C) : ShareRel x i st st :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ h => absurd rfl h⟩

theorem shareRel_trans (x : Point) (i : C.Party) (a b c : LazyState C) (hab : ShareRel x i a b)
    (hbc : ShareRel x i b c) : ShareRel x i a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1, hbc.2.2.1.trans hab.2.2.1, hbc.2.2.2.1.trans hab.2.2.2.1,
    fun k v h => hbc.2.2.2.2.1 k v (hab.2.2.2.2.1 k v h), fun k h => by
      by_cases hb : b.cache k = a.cache k
      · exact hbc.2.2.2.2.2 k (hb ▸ h)
      · exact hab.2.2.2.2.2 k hb⟩

/-- A share of operator `i` at `x` reads the term slots of `x` that `i` is not in, and the masks. -/
theorem evalShare_spec (layout : Layout) (master : MasterKey C) (hinj : Function.Injective master.seeds)
    (i : C.Party) (J : C.Quorum) (x : Point) (ec : Message) :
    Keeps (fun st : LazyState C => st.master = master) (ShareRel x i)
      (evalShare (lazyWorld C).hash (master.keys i) i J x ec) := by
  have hrefl := shareRel_refl (C := C) x i
  have htrans := shareRel_trans (C := C) x i
  unfold evalShare Tsig.eval
  refine Keeps.bind htrans (Keeps.mapM hrefl htrans _ _ fun T hT => ?_) fun _ =>
    Keeps.bind htrans (Keeps.mapM hrefl htrans _ _ fun j _ => ?_) fun _ => Keeps.pure hrefl _
  · have hiT : i ∉ T.1 := not_mem_of_mem_L (of_decide_eq_true (List.mem_filter.mp hT).2)
    have hseed : ((master.keys i).withParam ⟨0, 0⟩).seed T = master.seeds T := by
      simp [OperatorKeys.withParam, MasterKey.keys, Committee.holders, hiT]
    rw [hseed]
    refine Keeps.map (Keeps.map ?_ _) _
    intro s hs r hr
    rcases read_spec _ s r hr with ⟨hnone, -⟩ | ⟨slot, hslot, h, hv⟩
    · rw [hs, Layout.slotOf_eq layout hinj] at hnone
      cases hnone
    · rw [hs, Layout.slotOf_eq layout hinj] at hslot
      cases hslot
      rw [h]
      refine ⟨hs, rfl, rfl, rfl, rfl, fun k v hk => ?_, fun k hk => ?_⟩
      · by_cases hkT : k = (T, x)
        · subst hkT; rw [hv v hk]; simp
        · simp [Function.update_of_ne hkT, hk]
      · by_cases hkT : k = (T, x)
        · subst hkT; exact ⟨rfl, hiT⟩
        · simp [Function.update_of_ne hkT] at hk
  · refine keeps_mask (fun s s' h hs => ⟨by rw [h]; exact hs, by rw [h], by rw [h], by rw [h], by rw [h],
      fun k v hk => by rw [h]; exact hk, fun k hk => by rw [h] at hk; exact absurd rfl hk⟩) _ _ _ _

/-- The reachable history of the lazy world. -/
def LazyState.History {C : Committee} (st : LazyState C) (log : Log C) : Prop :=
  st.Slack log ∧ log.corrupt.card < C.t ∧
  (∀ x ec, (log.queried x ec).Nonempty →
    log.context x = some ec ∧ (x ∈ st.points ∨ x ∈ st.completed)) ∧
  (∀ x, x ∈ st.completed ↔ log.Exposed x) ∧
  (∀ x ∈ st.completed, (∀ T, (st.cache (T, x)).isSome) ∧
    st.f x = some (termSum fun T => lowHalf ((st.cache (T, x)).getD 0)))

/-- One step of the lazy world with no hit keeps the reachable history. -/
def HistoryStep (C : Committee) : Prop :=
  Layout → ∀ (st : LazyState C × Log C) (t : (DistinguisherSpec C).Domain),
    Function.Injective st.1.master.seeds → st.1.History st.2 →
    (¬ ∃ T, HitAt st.1.master.seeds st.2.corrupt T t) →
    ∀ r ∈ support ((lazyWorld C).step st t), r.2.1.History r.2.2

theorem lazyWorld_State : (lazyWorld C).State = LazyState C := rfl

theorem lazyWorld_master (st : LazyState C) : (lazyWorld C).master st = st.master := rfl

theorem lazyWorld_expose : (lazyWorld C).expose = lazyExpose := rfl

theorem lazyWorld_value : (lazyWorld C).value (lazyWorld C).hash = lazyValue := rfl

/-- More corrupt operators and more shares expose more points. -/
theorem exposed_mono {log log' : Log C} (hc : log.corrupt ⊆ log'.corrupt)
    (hq : ∀ x ec, log.queried x ec ⊆ log'.queried x ec) {x : Point} (h : log.Exposed x) : log'.Exposed x := by
  obtain ⟨ec, h⟩ := h
  exact ⟨ec, h.trans (Finset.card_le_card (Finset.union_subset_union hc (hq x ec)))⟩

theorem step_corrupt_some {log next : Log C} {i : C.Party} (h : log.step true (.corrupt i) = some next) :
    next = { log with corrupt := insert i log.corrupt } ∧ (insert i log.corrupt).card ≤ C.t - 1 := by
  simp only [Log.step] at h
  split_ifs at h with hc
  exact ⟨(Option.some.inj h).symm, not_lt.mp hc⟩

theorem step_eval_some {log next : Log C} {i : C.Party} {J : C.Quorum} {x : Point} {ec : Message}
    (h : log.step true (.eval i J x ec) = some next) :
    (∀ ec', log.context x = some ec' → ec' = ec) ∧ next.corrupt = log.corrupt ∧
      (∀ y e, next.queried y e = if y = x ∧ e = ec then insert i (log.queried x ec) else log.queried y e) ∧
      next.context x = some ec ∧ (∀ y, y ≠ x → next.context y = log.context y) := by
  simp only [Log.step] at h
  split_ifs at h with hc
  obtain rfl := (Option.some.inj h).symm
  have hctx : ∀ ec', log.context x = some ec' → ec' = ec := fun ec' h' => by
    by_contra hne
    exact hc (Or.inr (Or.inr ⟨trivial, by simp [h', hne]⟩))
  refine ⟨hctx, rfl, fun y e => ?_, ?_, fun y hy => by simp [Function.update_of_ne hy]⟩
  · by_cases hy : y = x
    · subst hy
      by_cases he : e = ec
      · subst he; simp
      · simp [he]
    · simp [hy]
  · cases hcx : log.context x with
    | none => simp
    | some e => simp [hctx e hcx]

/-- With the history, a point that is not completed has a term slot with no value. -/
theorem LazyState.History.free {st : LazyState C} {log : Log C} (h : st.History log) {x : Point}
    (hx : x ∉ st.completed) : ∃ T, st.cache (T, x) = none := by
  obtain ⟨hslack, -, hctx, hexp, -⟩ := h
  obtain ⟨T, hT, hq⟩ := exists_free_term log x (fun h' => hx ((hexp x).mpr h')) fun ec ec' h1 h2 =>
    Option.some.inj ((hctx x ec h1).1.symm.trans (hctx x ec' h2).1)
  exact ⟨T, hslack x hx T hT hq⟩

end ThresholdLeanXmss.Tprf
